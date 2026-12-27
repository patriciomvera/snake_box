import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2477624 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16175194321) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 14227767301) (lf 6644129827) (lf 6644129827)) (lf 95509714816837451367415836) (lf 119311307448473)) (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 13422362641) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 69825364418591)) (node (node (lf 30238650343447) (lf 3391797) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 981871590655615122) (lf 3457383) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825655849) (lf 131956831289446) (lf 3825655849) (lf 3825655849)) (lf 5839151123) (lf 110016382146554406048989228))) (node (node (node (lf 873787397950718084) (lf 208915598770268) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 16912449541) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 12765561280206010400794)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 16643981329) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 140202699579599)) (node (node (lf 118208171532435) (lf 3375425) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (lf 14027432139) (lf 6912811049)) (node (node (lf 14832345243) (lf 3482023) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 1531274456545771588) (lf 8855504637150434525356))) (node (node (node (lf 1368199) (lf 1720444884026638398) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 13422362631) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866527) (lf 68725718605909)) (node (node (lf 12013756563) (lf 3522847) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 128653061865496) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 101715094462613) (lf 3457359) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447573) (lf 139651399532616) (lf 103916265447573) (lf 103916265447573)) (lf 6375989319) (lf 59930565173323)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 3162371) (lf 1679505) (lf 1679505)) (node (lf 3288670247) (lf 16643981319) (lf 3288670247) (lf 3288670247)) (lf 1597507) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3424553) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 16643981352) (lf 16040452263) (lf 16040452263)) (lf 972891882211819656) (lf 6778560549)) (node (node (lf 50031738740763) (lf 3178845) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 138552827412566) (lf 105015777091751) (lf 105015777091751)) (lf 12396716465226540220432) (lf 129758144315562)) (node (node (lf 2214830105) (lf 1105925) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 999917878962077846) (lf 140203773452463)))) (node (node (node (node (lf 548883) (lf 811091) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 16711884953)) (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 14362001425) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 14967070927)) (node (node (lf 47832446984211) (lf 3359031) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (lf 129207314768067) (lf 15503769766)) (node (node (lf 4093878299) (lf 3441003) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136297) (lf 131957099724906) (lf 66524279136297) (lf 66524279136297)) (lf 14698586323) (lf 139104127639781))) (node (node (node (lf 303109) (lf 1711436585126035516) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 1187847) (lf 125906229436579) (lf 125906229436579)) (lf 8523341879) (lf 121510733439131)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 1827037)) (node (node (lf 7895918115861830975622) (lf 3522881) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 8121000009)) (node (node (lf 12684861589) (lf 3473779) (lf 12684861589) (lf 12684861589)) (lf 101717040857240) (lf 1531274456545656852) (lf 1957999))) (node (node (node (lf 900799099506311300) (lf 140203706269886) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617059360931) (lf 14362001415) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196298414) (lf 68725718556749)) (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 139648178307096) (lf 4228243495) (lf 4228243495)) (lf 8486430125394151096454) (lf 6913024067)) (node (node (lf 88520954912905) (lf 3391829) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571348) (lf 126458065109076) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448519) (lf 13355938164705535475786)) (node (node (lf 10805829787) (lf 3441021) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 1540282755446358038) (lf 132507192090831))) (node (node (node (lf 918828892453732484) (lf 3227907) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 17046683655) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644392003) (lf 16980353229)) (node (node (lf 99516339658901) (lf 3244331) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719401) (lf 102266661453876) (lf 3288719401) (lf 3288719401)) (lf 58829979623499) (lf 15839568036)) (node (node (lf 10404369013426366930962) (lf 3162463) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 105015642841239) (lf 128657491050586) (lf 105015642841239) (lf 105015642841239)) (lf 16174948559) (lf 68727060930667)) (node (node (lf 10805829785) (lf 10200743941) (lf 10805829785) (lf 10805829785)) (lf 33539064504365) (lf 136903762043093) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335429) (lf 1728691) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 52233044189259)) (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 125907840311491) (lf 17114587351)) (node (node (lf 84023517546408279781031942) (lf 3506487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959840787) (lf 131953610063926) (lf 3959840787) (lf 3959840787)) (lf 1679437) (lf 8121016421)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 136355548954736) (lf 8120639541) (lf 8120639541)) (lf 14430134467) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 139104060407996) (lf 1351813) (lf 1351813)) (node (lf 1026919682161262724) (lf 327687) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 69823216705583) (lf 120410684874907)) (node (node (lf 82814444134824463330082835) (lf 3490073) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 100065759117336) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 1810649)) (node (node (lf 1253401) (lf 3195205) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782356) (lf 117661166649416) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 8121098281)) (node (node (lf 1302559) (lf 3375481) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 121510330785941) (lf 62129856929839))) (node (node (node (lf 237573) (lf 17114800369) (lf 237573) (lf 237573)) (node (lf 819750800901554310) (lf 15301640199) (lf 819750800901554310) (lf 819750800901554310)) (lf 4228358193) (lf 14832853205)) (node (node (lf 46731190542357) (lf 3309861) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 13422362664) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 106993846205060452603936802)) (node (node (lf 6789122479188201341064) (lf 3408215) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499191) (lf 138552693194836) (lf 1499191) (lf 1499191)) (lf 16040714443) (lf 13355938164155175485482)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 119311441748167) (lf 132507192058031))) (node (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 327697) (lf 58827831894059) (lf 58827831894059)) (lf 14161584323) (lf 9298154428528259072156)) (node (node (lf 6641530511650192507012) (lf 3522861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703081) (lf 119858847760436) (lf 7583703081) (lf 7583703081)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (node (lf 828762948696850582) (lf 139652607492186) (lf 828762948696850582) (lf 828762948696850582)) (lf 8855378520966094717072) (lf 59930565189677)) (node (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 14564384921) (lf 7584211053)))) (node (node (node (node (lf 1597575) (lf 16711884985) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 16107044869) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 52232909905947)) (node (node (lf 1319057) (lf 3490067) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 15704342545) (lf 3288703013) (lf 3288703013)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 100615985504407) (lf 3440955) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170915) (lf 109963645616186) (lf 12148170915) (lf 12148170915)) (lf 5436448837) (lf 7584145481)) (node (node (lf 85837127663781805736280084) (lf 3375473) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825541145) (lf 139654620758136) (lf 3825541145) (lf 3825541145)) (lf 8043744303020015894674) (lf 139104127590605))) (node (node (node (lf 319495) (lf 210015244632126) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 12214255623) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 990912328639266970)) (node (node (lf 14161191059) (lf 3277083) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 1777825)) (node (node (lf 10330428900450345598996) (lf 3457353) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916265447603) (lf 128656283091016) (lf 103916265447603) (lf 103916265447603)) (lf 6376005711) (lf 1925227)) (node (node (lf 6375612447) (lf 3473785) (lf 6375612447) (lf 6375612447)) (lf 32439015923739) (lf 990910679573217476) (lf 69826438324327))) (node (node (node (lf 630829) (lf 2072825) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 15704342535) (lf 26940786663461) (lf 26940786663461)) (lf 1441185969646010416) (lf 121510733455565)) (node (node (lf 83418980732527781374738436) (lf 3260711) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 15301640232) (lf 11745452199) (lf 11745452199)) (lf 972891882211819716) (lf 59930162520101)) (node (node (lf 7969822190145161576584) (lf 3359067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437233557518980268054) (lf 126458199326806) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 122609976533143) (lf 131407411994799))) (node (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 12214255633) (lf 102816082665643) (lf 102816082665643)) (lf 945866985711370435) (lf 52232909938719)) (node (node (lf 7822230220957885309060) (lf 3309873) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080961229026328720) (lf 131953475846196) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 120410416455883) (lf 61029808365639)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825655861) (lf 136354743648356) (lf 3825655861) (lf 3825655861)) (lf 5704933443) (lf 68727060930637)) (node (node (lf 2886000675) (lf 12482723845) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 14564368585) (lf 62129722499121))))) (node (node (node (node (node (lf 286725) (lf 16175177937) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 136903762026649)) (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 13422960712) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 12913148743045081579550)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 109963377180726) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 15973802182)) (node (node (lf 1286173) (lf 3228009) (lf 1286173) (lf 1286173)) (node (lf 3825655833) (lf 136354877866086) (lf 3825655833) (lf 3825655833)) (lf 6107586627) (lf 132507057873125))) (node (node (node (lf 1089541) (lf 208915598770236) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 12765570287405265141786)) (node (node (lf 1812111379) (lf 3162391) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 16644186232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 140202699579551)) (node (node (lf 118209782145171) (lf 3408193) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (lf 13758980293) (lf 8121098341)) (node (node (lf 10805813397) (lf 3359091) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 1531274456545771540) (lf 9298240007368015970476))) (node (node (node (lf 1630343) (lf 17114718431) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 13422878792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833775) (lf 51133398294557)) (node (node (lf 14161240211) (lf 3178785) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 131951596797976) (lf 3154468903) (lf 3154468903)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 101715631349911) (lf 3178833) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (lf 7449731143) (lf 59930565173291)) (node (node (lf 6375596055) (lf 3375485) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 1761367) (lf 69826438291503))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (node (lf 3825541159) (lf 16644104312) (lf 3825541159) (lf 3825541159)) (lf 4765294659) (lf 14832804045)) (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 16912449576) (lf 16040583343) (lf 16040583343)) (lf 972891882211803272) (lf 13134568224772871192612)) (node (node (lf 50031738707987) (lf 3195229) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 139652339056726) (lf 105015777091735) (lf 105015777091735)) (lf 14027448525) (lf 130857655943338)) (node (node (lf 10625473221738958618640) (lf 139269) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094124077) (lf 999917328870719638) (lf 9372026984762366017742)))) (node (node (node (node (lf 548899) (lf 811059) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 14630821978) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 136903761928345)) (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 14362484822) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 17114587355)) (node (node (lf 47832447049751) (lf 3408183) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 6241361947) (lf 3457387) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136281) (lf 136355146301546) (lf 66524279136281) (lf 66524279136281)) (lf 14295916739) (lf 130307900350669))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 1187975) (lf 125906229502117) (lf 125906229502117)) (lf 8523341871) (lf 122610245066955)) (node (node (lf 3422740499) (lf 3375385) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 1827033)) (node (node (lf 7896026202252887867526) (lf 3547567) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661834773) (lf 138550948364346) (lf 33538661834773) (lf 33538661834773)) (lf 15906513101) (lf 8120999977)) (node (node (lf 14832345237) (lf 3506547) (lf 14832345237) (lf 14832345237)) (lf 136351858475188) (lf 119311307530437) (lf 62129856929895))) (node (node (node (lf 237585) (lf 17114833145) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 14362402902) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196298398) (lf 68725718556701)) (node (node (lf 46730922074131) (lf 3178789) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 12080021544) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 6913024035)) (node (node (lf 101715631349909) (lf 3424597) (lf 101715631349909) (lf 101715631349909)) (node (lf 828761849185206420) (lf 128657088397396) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040730831) (lf 13355938164705535475754)) (node (node (lf 10805829783) (lf 3473789) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 1540278906820018198) (lf 132507192090799))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 16980353181)) (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703087) (lf 109963242962996) (lf 7583703087) (lf 7583703087)) (lf 50033081278531) (lf 15369535652)) (node (node (lf 87421711769747) (lf 3211615) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 131956025983066) (lf 105015642742935) (lf 105015642742935)) (lf 14027432137) (lf 62129722712141)) (node (node (lf 10805813401) (lf 10201636888) (lf 10805813401) (lf 10805813401)) (lf 33539064504349) (lf 119311441764505) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597573) (lf 1720498) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 15436128358) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913260) (lf 52233044189211)) (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 14967038111)) (node (node (lf 87421443301523) (lf 3522871) (lf 87421443301523) (lf 87421443301523)) (node (lf 92484965266054652776169490) (lf 136351656640566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5167996997) (lf 6913040457)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 138554572243056) (lf 31339638497305) (lf 31339638497305)) (lf 14430134419) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 2089087) (lf 1613957) (lf 1613957)) (node (lf 1026919682631049348) (lf 1105960) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216705567) (lf 999920078253867210)) (node (node (lf 10134659219) (lf 3162395) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 102264782405656) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 1810641)) (node (node (lf 18143619768341) (lf 3227973) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363446580124630417428) (lf 119860189937736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 7583899689)) (node (node (lf 2214846491) (lf 3408249) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 117112149942421) (lf 69826572574823))) (node (node (node (lf 368645) (lf 2089209) (lf 368645) (lf 368645)) (node (lf 1035923583015338118) (lf 15301927012) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4228358177) (lf 14832853197)) (node (node (lf 46732801155093) (lf 3162407) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 14227767336) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 1876069)) (node (node (lf 7969714099905612644488) (lf 3424599) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 131407546245323)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 119311441748119) (lf 140203907735759))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 1187880) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 1826911)) (node (node (lf 7822122132367603810436) (lf 3457327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 125356405981236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12175328513094859710530) (lf 7449927779)) (node (node (lf 120407060603027) (lf 3228003) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 126459138850916) (lf 855785096552431766) (lf 855785096552431766)) (lf 1728595) (lf 68726792478797)) (node (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 4094074925) (lf 136903762043081) (lf 62129856946225)))) (node (node (node (node (lf 1335443) (lf 16711876792) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 16107217008) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 52232909840411)) (node (node (lf 1450129) (lf 3522835) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 3522875) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (lf 6241787981) (lf 7584145449)) (node (node (lf 10805813403) (lf 3408241) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 139654889193596) (lf 8120639529) (lf 8120639529)) (lf 1744981) (lf 139104127590573))) (node (node (node (lf 581639) (lf 210015244501054) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 12214919222) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 999919527894007962)) (node (node (lf 10403111059) (lf 3293467) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 119856968712216) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 1712289)) (node (node (lf 10330428896601853558792) (lf 3162443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973740197) (lf 131954818023496) (lf 101716973740197) (lf 101716973740197)) (lf 7449747535) (lf 61030211084387)) (node (node (lf 2080595991) (lf 3506553) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 990910679573217428) (lf 61030076833871))) (node (node (node (lf 9887797121271134814212) (lf 2072817) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 15704580202) (lf 22542605918217) (lf 22542605918217)) (lf 1441185969646010400) (lf 139103053766869)) (node (node (lf 83418980840616371454885892) (lf 3309863) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226795) (lf 15435874344) (lf 12819226795) (lf 12819226795)) (lf 7969930299079227113608) (lf 55531981545509)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835849238) (lf 128657222615126) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 130857723322570)) (node (node (lf 8191210140627843104918) (lf 3506559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 999917878962176198) (lf 140203773485263))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 12215001142) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 69825364451407)) (node (node (lf 1237015) (lf 3162419) (lf 1237015) (lf 1237015)) (node (lf 131953275027600) (lf 136351522422836) (lf 131953275027600) (lf 131953275027600)) (lf 129206509478091) (lf 61029808365607)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 138553766936676) (lf 31339772813353) (lf 31339772813353)) (lf 5704933395) (lf 68727060930605)) (node (node (lf 3422871587) (lf 12483338298) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 16711885013) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 286727) (lf 16175177905) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 16711885001)) (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 14227767313) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 12913288357382577569822)) (node (node (lf 47832447000599) (lf 3506485) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187619) (lf 116560447045686) (lf 3557187619) (lf 3557187619)) (lf 129206509461699) (lf 15973802150)) (node (node (lf 2214830107) (lf 3359083) (lf 2214830107) (lf 2214830107)) (node (lf 8120639543) (lf 138553901154406) (lf 8120639543) (lf 8120639543)) (lf 6107586579) (lf 132507057873101))) (node (node (node (lf 73733) (lf 208915598639164) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (lf 4228309039) (lf 122610379350219)) (node (node (lf 3422724115) (lf 3211543) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 16912449553) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 118209782210711) (lf 3440961) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 128655343566906) (lf 12550824083) (lf 12550824083)) (lf 14832738507) (lf 7584129097)) (node (node (lf 12684894365) (lf 3391859) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 1531270608053633044) (lf 9298226494919463764140))) (node (node (node (lf 40134926082057) (lf 17114718399) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 14227767303) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833759) (lf 68725718605901)) (node (node (lf 7748434236364146507923) (lf 3211553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 136349643374616) (lf 4228243499) (lf 4228243499)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 101715094462601) (lf 3342673) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996881045) (lf 119860995244116) (lf 103915996881045) (lf 103915996881045)) (lf 7449862223) (lf 61030076801067)) (node (node (lf 6375858207) (lf 3391869) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 52232641470487) (lf 110620845065368920025317422))) (node (node (node (lf 1679517) (lf 3195139) (lf 1679517) (lf 1679517)) (node (lf 3288670245) (lf 16912449543) (lf 3288670245) (lf 3288670245)) (lf 5033746499) (lf 16980353237)) (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 17046683688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107859607) (lf 125358956118106) (lf 101717107859607) (lf 101717107859607)) (lf 14027448521) (lf 1941613)) (node (node (lf 88521357631641) (lf 1187845) (lf 88521357631641) (lf 88521357631641)) (lf 4094124061) (lf 14564384981) (lf 9372026984762366017710)))) (node (node (node (node (lf 9518817198302440767492) (lf 679987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 15301640197) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 9150562459341049888920)) (node (node (lf 1187857) (lf 3162383) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 14630469649) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571876035) (lf 14967070879)) (node (node (lf 84022336846697872777953286) (lf 3424567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 126456051843126) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 130857387475110)) (node (node (lf 2214830101) (lf 3195245) (lf 2214830101) (lf 2214830101)) (node (lf 3825639465) (lf 138554169589866) (lf 3825639465) (lf 3825639465)) (lf 14295916691) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 16980484317) (lf 1122437) (lf 1122437)) (node (lf 810742502000967812) (lf 10200743943) (lf 810742502000967812) (lf 810742502000967812)) (lf 8523341855) (lf 122610245066907)) (node (node (lf 3422773267) (lf 3408153) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 10200875032) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 1827025)) (node (node (lf 7896026205551489900678) (lf 3391811) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93089501971846011145191444) (lf 139650460008506) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832738501) (lf 6778593321)) (node (node (lf 14832607389) (lf 3539315) (lf 14832607389) (lf 14832607389)) (lf 136351858475160) (lf 119311307530389) (lf 69826572574827))) (node (node (node (lf 368657) (lf 17114833137) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 14630469639) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196232862) (lf 12839352759550854397980)) (node (node (lf 46732801122323) (lf 3195173) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 12214255656) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 7181459523)) (node (node (lf 101715094446217) (lf 3490133) (lf 101715094446217) (lf 101715094446217)) (node (lf 846776247694688404) (lf 131955623329876) (lf 846776247694688404) (lf 846776247694688404)) (lf 13893198023) (lf 13355938164705535279146)) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 1540282755446259734) (lf 140203907735783))) (node (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 10200743953) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703017) (lf 116560312827956) (lf 3288703017) (lf 3288703017)) (lf 58829979639883) (lf 129757741613220)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552530086) (lf 136354072559706) (lf 855785096552530086) (lf 855785096552530086)) (lf 16174948557) (lf 62129722712109)) (node (node (lf 725166411895472272) (lf 327685) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860085) (lf 14564384969) (lf 9372022478413690945710)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 15704342533) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913244) (lf 51133398278171)) (node (node (lf 663569) (lf 3293455) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 15435874321) (lf 4094009387) (lf 4094009387)) (lf 117111747322053) (lf 17114587343)) (node (node (lf 100615582834835) (lf 3359035) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 138550679928886) (lf 12282405043) (lf 12282405043)) (lf 6241755211) (lf 6913040425)) (node (node (lf 6241361941) (lf 3309935) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119913) (lf 139654083887216) (lf 66524279119913) (lf 66524279119913)) (lf 14698569923) (lf 132507057823949))) (node (node (node (lf 73735) (lf 69826438225983) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 12080021511) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 999920078253867162)) (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 109961363914776) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 1810593)) (node (node (lf 31337759301653) (lf 3342661) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464594523139899412) (lf 125357748158536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 8120770601)) (node (node (lf 2214846487) (lf 3424633) (lf 2214846487) (lf 2214846487)) (lf 33539064422427) (lf 119311307415701) (lf 69826572574799))) (node (node (node (lf 630789) (lf 2089201) (lf 630789) (lf 630789)) (node (lf 1035927981061849222) (lf 15435874311) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 4228259873) (lf 16980353243)) (node (node (lf 46732801187861) (lf 3211559) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 14362001448) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 6778806309)) (node (node (lf 7969822190145161576596) (lf 3490135) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437260579666835947558) (lf 119861129461846) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 131407546245291)) (node (node (lf 12819095703) (lf 3408255) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 122609976631447) (lf 140203773485287))) (node (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161600707) (lf 52232909938767)) (node (node (lf 7822230218758660702340) (lf 3178801) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 126455917625396) (lf 132503030849709) (lf 132503030849709)) (lf 12175328519692063703115) (lf 6913024071)) (node (node (lf 120409073885339) (lf 3309923) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 128658162139236) (lf 855784546461073558) (lf 855784546461073558)) (lf 5839167571) (lf 68726792478765)) (node (node (lf 3422855203) (lf 12214255621) (lf 3422855203) (lf 3422855203)) (lf 4094074909) (lf 119311441666201) (lf 7584210993)))) (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 16643981317) (lf 55528894308389) (lf 55528894308389)) (lf 4228341815) (lf 12765570287955625001034)) (node (node (lf 1712273) (lf 3178773) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 7822338331541218279556) (lf 140202699612367)) (node (node (lf 118209782161559) (lf 3277117) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550856883) (lf 117660227125306) (lf 12550856883) (lf 12550856883)) (lf 7315497029) (lf 8121016393)) (node (node (lf 10537361557) (lf 3441009) (lf 10537361557) (lf 10537361557)) (lf 8120639513) (lf 51132995624981) (lf 9298240007368016167116))) (node (node (node (lf 1122439) (lf 1720444884026638398) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 12482723847) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 1810525)) (node (node (lf 12013723795) (lf 3490077) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 125354526933016) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 999920078052524192)) (node (node (lf 10330428900450345598984) (lf 3195211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101716973740181) (lf 136352864600136) (lf 101716973740181) (lf 101716973740181)) (lf 6375989323) (lf 61030211084363)) (node (node (lf 4228112411) (lf 3539321) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 972894631594852500) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 2040049) (lf 1286289) (lf 1286289)) (node (lf 2751782949) (lf 16107044871) (lf 2751782949) (lf 2751782949)) (lf 1441185969377509408) (lf 121510733455517)) (node (node (lf 86321931657363) (lf 3375401) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 15704342568) (lf 16040452267) (lf 16040452267)) (lf 936859236700815496) (lf 7315693637)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (node (lf 11437260579116744491030) (lf 131955757547606) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62127843434573) (lf 130857723322538)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 999917878962176150) (lf 140203773485231))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 69825364451359)) (node (node (lf 30238247673875) (lf 3277107) (lf 30238247673875) (lf 30238247673875)) (node (lf 131953275011216) (lf 138550545711156) (lf 131953275011216) (lf 131953275011216)) (lf 120410282221763) (lf 56631493189671)) (node (node (lf 120409073868947) (lf 3408231) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 139653278580836) (lf 31339772813337) (lf 31339772813337)) (lf 6107619411) (lf 68726792429645)) (node (node (lf 6644097059) (lf 13422362629) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 14564368537) (lf 16175194349))))) (node (node (node (node (node (lf 286739) (lf 1085498367919390896) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 14362386518) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 14564270233)) (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 14228267092) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 14967070935)) (node (node (lf 30238650327059) (lf 3522869) (lf 30238650327059) (lf 30238650327059)) (node (lf 3557187603) (lf 117659958689846) (lf 3557187603) (lf 3557187603)) (lf 129207314800843) (lf 130857387475110)) (node (node (lf 1946378261) (lf 3391851) (lf 1946378261) (lf 1946378261)) (node (lf 31339772715033) (lf 139653412798566) (lf 31339772715033) (lf 31339772715033)) (lf 14430150867) (lf 132507057873069))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (lf 4228309023) (lf 121510733439179)) (node (node (lf 5570207763) (lf 3227927) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 14967087313)) (node (node (lf 6715326495144419672198) (lf 3473729) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6863008549520194945170) (lf 131953878499386) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906480331) (lf 7584129065)) (node (node (lf 14832378013) (lf 3424627) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 12544200348022960848916) (lf 9298240007367613317292))) (node (node (node (lf 684626317392527492) (lf 17114587327) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 14228185172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 860289795624386718) (lf 68725718605853)) (node (node (lf 1220629) (lf 3244321) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 138548666662936) (lf 7449468971) (lf 7449468971)) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 119309428007063) (lf 3375445) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163571364) (lf 125358553464916) (lf 846777897163571364) (lf 846777897163571364)) (lf 100949364644900102929465414) (lf 58830516477995)) (node (node (lf 86441664369572614550798358) (lf 3416479) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559963) (lf 1540282755446358086) (lf 132507192090855))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (node (lf 3288670217) (lf 16912539772) (lf 3288670217) (lf 3288670217)) (lf 6644359235) (lf 14832803997)) (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (lf 50032947060803) (lf 15839568068)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (lf 132505178595529) (lf 62129722712165)) (node (node (lf 10805829789) (lf 1187973) (lf 10805829789) (lf 10805829789)) (lf 8389107771) (lf 119311441764553) (lf 8855513644349823500462)))) (node (node (node (node (lf 1204357) (lf 203416228479026) (lf 1204357) (lf 1204357)) (node (lf 801734203301724323) (lf 15301910628) (lf 801734203301724323) (lf 801734203301724323)) (lf 139100905971869) (lf 1794139)) (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 14967038159)) (node (node (lf 84023517438318590189256710) (lf 3473719) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840803) (lf 128655075131446) (lf 3959840803) (lf 3959840803)) (lf 1053962173398212802) (lf 7584145509)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 139653681234026) (lf 3825639449) (lf 3825639449)) (lf 14698602707) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 16980484285) (lf 1220741) (lf 1220741)) (node (lf 1026915284114751620) (lf 10201653272) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823216705591) (lf 122610245001371)) (node (node (lf 5570256915) (lf 3424537) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 98966247473176) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 1826977)) (node (node (lf 7896026205551422750854) (lf 3424579) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782372) (lf 116561655005256) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 8121098313)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136351858458776) (lf 121510330785989) (lf 62129856929871))) (node (node (node (lf 630801) (lf 2089213) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 14630838362) (lf 127005875364007) (lf 127005875364007)) (lf 1144019320927797406) (lf 12839492372788972978204)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 91277957943850287122169894) (lf 12482723880) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 4899528773) (lf 7181459491)) (node (node (lf 101715631349897) (lf 3359063) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 136353669906516) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972619) (lf 13355929156955920744490)) (node (node (lf 10671579287) (lf 3539325) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 12617996332616565440534) (lf 132507192058063))) (node (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 32438747488291) (lf 10201735192) (lf 32438747488291) (lf 32438747488291)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3457325) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703085) (lf 117659824472116) (lf 7583703085) (lf 7583703085)) (lf 58829979607107) (lf 129757741613220)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530070) (lf 138553095848026) (lf 855785096552530070) (lf 855785096552530070)) (lf 16174948553) (lf 68726792478821)) (node (node (lf 1335331) (lf 1089576) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 16711885015) (lf 1974385)))) (node (node (node (node (lf 1335431) (lf 25233924152) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 15704563818) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 52232909905995)) (node (node (lf 1187977) (lf 3326223) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 15436226662) (lf 7315234859) (lf 7315234859)) (lf 125907840344261) (lf 17114587295)) (node (node (lf 118207768879251) (lf 3391803) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550840499) (lf 139650191573046) (lf 12550840499) (lf 12550840499)) (lf 7315497035) (lf 8121098343)) (node (node (lf 6241624093) (lf 3342703) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 138555109113976) (lf 66524279119897) (lf 66524279119897)) (lf 14698569875) (lf 132507057823917))) (node (node (node (lf 188423) (lf 210015244632158) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 12080701492) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 999920078253801626)) (node (node (lf 12013707411) (lf 3244315) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 1777873)) (node (node (lf 31338296188951) (lf 3342663) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608667668) (lf 126457259802696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465223) (lf 13282196226605524254760)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (lf 34638576050203) (lf 121510330671253) (lf 69826572574767))) (node (node (node (lf 368669) (lf 16980582641) (lf 368669) (lf 368669)) (node (lf 1035927981531652230) (lf 15436144742) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4094042145) (lf 14832853149)) (node (node (lf 83417800140907063963435012) (lf 3227943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 14630469672) (lf 16040468655) (lf 16040468655)) (lf 110514274869385) (lf 59930162520133)) (node (node (lf 7969822186296669536392) (lf 3539287) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579666835947542) (lf 125358687682646) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 130307900137643)) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 118211661586583) (lf 131407411994831))) (node (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318601250) (lf 12080783412) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14161633475) (lf 69825364451415)) (node (node (lf 7822230220957683957892) (lf 3211569) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318457409680) (lf 128654940913716) (lf 97318457409680) (lf 97318457409680)) (lf 113813212455107) (lf 7449927719)) (node (node (lf 102815008776339) (lf 3375461) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 131956697071716) (lf 1515577) (lf 1515577)) (lf 6107603027) (lf 68727060930661)) (node (node (lf 6644080675) (lf 12214902838) (lf 6644080675) (lf 6644080675)) (lf 8389107765) (lf 136903762043033) (lf 7584194609)))) (node (node (node (node (lf 1597603) (lf 68726792364093) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 12765570287955625000986)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 16107315312) (lf 7315234853) (lf 7315234853)) (lf 8412634141899923931268) (lf 140202699612319)) (node (node (lf 100615985488019) (lf 3350935) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 119859250413626) (lf 12282388643) (lf 12282388643)) (lf 7315628109) (lf 8121016361)) (node (node (lf 12684861595) (lf 3457393) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 51132995510293) (lf 9298240007368016167084))) (node (node (node (lf 1237127) (lf 1720444884026638398) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 12483354682) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866543) (lf 51133398294605)) (node (node (lf 14161207443) (lf 3408159) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 126454038577176) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 10330428900450345582600) (lf 3342667) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916265447589) (lf 138551887888456) (lf 103916265447589) (lf 103916265447589)) (lf 7449731147) (lf 61030211084331)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 990909030104334484) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 139654890193136) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 16107233392) (lf 26940786663433) (lf 26940786663433)) (lf 1441184869865881632) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3408169) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 16107044904) (lf 12819226791) (lf 12819226791)) (lf 972888033719779464) (lf 7315693605)) (node (node (lf 50031738724379) (lf 3490139) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 136353804124246) (lf 101717107957911) (lf 101717107957911)) (lf 12396576851988690042896) (lf 1071986469458493610)) (node (node (lf 2214846489) (lf 57349) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 972895731106496662) (lf 140203773452495))) (node (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 46734412128323) (lf 69825364418639)) (node (node (lf 47830433718291) (lf 3375413) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (lf 129206375243971) (lf 13208364209366475784230)) (node (node (lf 837756402579759250) (lf 3424615) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 128658296356966) (lf 66524279136309) (lf 66524279136309)) (lf 5839151171) (lf 68726792429613)) (node (node (lf 3422904355) (lf 13422862408) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 136903762026697) (lf 132507192107217))))))
set_option maxRecDepth 524288 in
private def p2477624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc44f64c67891e16e262fc79b00d130466088c6718bd31a647f887f13a220da633c8d90376014400089df084610a40b28111116a27044524c5f98be3042632c4c30bc5317e50e8003026e317a631c9b318c3271c4e24c5f8052009422a881718b726e443c88e318ab09a44f64c1590de23fa608ca05182a28740018137037603ec028800113be30444fa8111114a219c45a8c5502c931662f4881a98ab27b462d8a11076200a4013802510a631644f883030666240443a88df18a931662f789e100460c5460983a306de093c1268c5898b7214c5128029004e17bc62d8c5d8746206a60bc02b004e305a62dc9f118b60c0c1994c5b91fe21fc4e8885d10721ecc50c4c59889a315e5d786930bb930464f68c57144a31641aa880d005600a40138025182209a446e88df10fe21d44e889490b4a28046048673107531660148025121221fc46e8c5498af00ac0138c5711ba237c43f8875121225241aa880d0b4a313c5004c578052009462acc1104d131262c385de986f2f1c47f4c15940a000c09b81bb01f600044ef8c4913ea0444453886b112230dc60a8a1098a7161c41d85e518a319cc2ee4c15982a27b260dc8551431305660a887f13a227840118c1b0e621cd41268a1913fa2ebc25e87030bc61ea43e6867310822892627c5870bca1a442ee4c4d8e3e27b261bc717143230dc42a8a24982b27944f0802b004e251c398871f0e6a286450889fd097a30543818a010fa21f3c2d28577011615cc504869b0bc530de4f189df102e26c443f89d1107620e42a28c36989331244068817189700ac01389b1136621fc43a89d11292169450085870bca1774339869110762892624c355188331044844c478f521c12622c5870bca177261cc5891871310e6158838988321fc61fc9b1102d30f6284863a987720ec3398677141230e63288634986f1f0c03b490790fa241a001c00313d930be6178948986b21fc4e8883898670ccc618c901185f21d4616c9b3102d30ae48a8816984f21ec4a64c21929a30764b88904981f271c4a44915936221be4e989d080a71a642f14003846a04dc0dd80fb00a60984437810513ea000c50e8c0f0a6a08d460989f100a2278c01480270002277c48a89f902ca0c7445a837510ce106c21e888f144a01dc165883913a221fc47f833707ee303642c8a20922b304c4f88c27060623fc43f891507c230341dd4c0f982627c460e89f907c2309c480887512461164606c42311b3214c512400393ea098411a87310e3e1cd450c8a1113fa1c2438284bb0f521f3460e8a2513f2236400182c91072274443f892108b20f9c42d8a20848f0c8418f80208007278c00189df00ee091c44888d7935e235a46cc71f14221cc450c89f5046a1c143e68a250e6a27f438484bb183a27e402880030002277c03a867f048e235443388b502ce15f42118c2090df014c11a8137037603ec02889e30002277c5028c1b143a30344fa81111826229445388a913e2219c435886f116a224446c816506060ee447f887f122a303c03b82c907c20eea607c2351836287400189df00ea091c38d8c0e981b08d460d8a1d047a30345084c1b8e3e306c5084c29859620e2613cc13077227c2612c3bb184721fc48a4c1d863a0dd460cc9e513c210ec21c808a87730c0c1dbc029004e0cca1dac4bd18290cb624c84e280a708d409b81bb01f600a401382c300a60edc1dc83b5183208f44fa871b0dee1c7c50c8a1d182627c419688ff10fe274441c8851144930660dd82c300a60ed41dc83b7046a04dc07d805113c600a401380030002277c5088c1d13ea091c46a88d711b2219c435886f116a2244454816700ee044433a857d1842287460989f1065a23fc43f894f183130863988a190e0a1c243d487cd094628942e38841183f254c4db89d6983b284411a8105140a306c50e8c0d981a27f43998c0e98371cd460689fc9833171c2518708982f15dc2d24c158b0e179c2ef4bef97de2402609c31507460dc2608c2f1181f217450c4c0d897a1c22029c05300a2000c000816504e623ae45c899311d5302e18183ed065d30262c385e90bb9301e18089d113ae21fc43b88ff12422434198845b02660d5a602c2bb04e5300e37586e90a5e1e5c0344c018dd61ba4297849c97eb15545fa4bff8fc215540454bfd850e1d8a5fdc6c10ece1d2a5fcc6c10ede1d225fbc9c313a626125fac2e301152fce40883c90c692fc6220843f01152fbe4e389b29777042c0848bba930326844c04bed818e168a5f5c2110dd92fa622086a310912f9e0be863497cb04141ab4be3847a0d525eecbdd129d2f8643380cd10ca00325efc8751292168a5eec87f128d2f2e006821f17952f6e2cb85950041197e32f806897b3102c3c84bd78eba1d8c15a852700d12f564478bd380b6220e433888297a321840064bcf8a121d825e6c00d1797016c43089bf11012f264d88bc793a624223c8c7910f1e01a25e2c5070d3a18ca5e1c42f10712f063bb8bbf87ee208a5dec4bd0bb52eee11f82411773003403b88651382223a5dbc88f00ed2ed64108bb390ee27225d8c46f0eb52ebe2c8859300412eb608e85de9757124c2de4ba9870a205a5d3caf50e2e2be25d2c39b15992e8e5a4871716992e861c2839115cd2e7e5cf8b7917061c3c5c84b9f973e2dcc38b8b76973f1c445cec7231701) (q (ReplayFast.packedGroup 6 0x21544338a1880ab000c50e839d13e223644fa8315140a03ec02a89e30056009c012800113be205c4d889b3137226ec43f887510f221ec4e88949127222c409f81b50222228c4318943189a284446e8a01191e16942f686ab0ae627f42f184a309a214ec46f85608a7714e429d48dd8b0e314c2f2841b0bba0dd434788dc91e726fc4b448df897a1cbc4fe48d98006040407d8a1d071628140158027102e26c44d9887f10ea24244e8894911b217942f68a0113fa169460b880d11be289442a872f1431237e4f189df085220e441d83550a8a1a0c165889792de21ce03b8873112d236650e838b102e26cc43a8949136221fc4e88a0511be289421488d891bf313c6478a0091b3323c6298a0080073254001487787da0ef222ac3771035000e001810501f627d4014802510b221744298a211432289443b845513e231c460983a318ba106c11a85fb140231ec63b84571832252222ac029004e00941fb833711e6240420d842308aa21d44fc88df063a0dd411a8c5490ef21645108027004a04fc4568875129223644f8887718b923661fb8c9890d7163c6464003992a000a228c80d0b49014623684c8800728142f788d90006070420d8a0501f6278c00089df084610a421589f913ea044418e8c71114e0dd44f8886b046a27b4448845100ee21fc29a805113a21f0446e8a108f831f0441b4baf86020cca001ca050bde2364502800301f63284500885910ba288450c8c8f128e21fc4e8895913c2008c61d883b10720f9c33987a90f5a27e42ee8a150ae6163c5d78a0917fa19042728620991f00ac0138c8e9943281407d85871812177c65089fd10ba286439989ec994319cc2c3802b005212f4508883b13a221fc4bb885910ba1aa45108a190b72126450686bf0eee1b8a64fc17d07b932763ca806898af1e0c40348dd93ca2784011824f049a2372470c9b711c1237662b808a80a319cc33d80510bb911460148027004a237447f826908a20cda45acbb3104901462c78a088007000c02888b51439150e3b288228767126437340518006150c08289f501f6014420d8c71076627c25d9cbb312050ece20d815d071e32641ef83b313f2326e18e83d699172ecc4a540518376000c2a1810513ea325402848778bf631dc5004051804e009409f88ab115e21fc43b89d1124a014263fc31d087a0f5a028c15d08b611740288a251096288463f83e7087a27e2028c05113c600044ef883b107219fc33b82c118d5150e2a180031169303625e8702916b0e7401380251915219e39889ec8a8701440dd800113be150c1a88111114a219c45a8165000603ec50e8c0d08360ecc63889f1071e32660148027004a04fc19b8c911159303650e8051037600044ef854306a204444528867116a05940018c0c992f0b7c0454c0d981a32561cc89ec981b009c012813f115e21dc492845b07ce3032649cc91124514ee29d88369923271c4804c8f8b4a305c2b98a09191b1a1c2ee4c8b902e04fc4dd8c8992e222c22a1c5431409321e24c86ea990b12f42f04c838f721bfa640c4950b712fc648489d3124122ce43b89b4911f23d4428c9bf11651fde4da89b71249150e4fa8383000606ec0138025027e22ac45788b110fe21dc43d89d1124a26ec3fb85431442106c02889e30002277c22d845d07ce27e40b288b510ce223c40b8a1d10a2289441d88390582151403b485193ca27844f189df17e2214429a8a1905d601da2a1c54313e931b60ec844e982320ec2a288388fef22c443d89bb115a21d44a488ab10fe27444848c1101f600ac01387f7144a10a441d8355102e19cc4068a1d0b4a302450047f7902e31b22a1c543144a10a43fb845c98230d4c6088a21115e21dc492815d08b631fe1ef83f707ce27c44fc8c7d862e0f5a608c8b110f626ec4578877124a22ac43f89d1182131ae03b8167111e316e4e088b4982311743fb854314491fde41c885b0fea28622a1c84b102e2872167c5c70a8620da09bc7b5106d000e608810513ea000c09b80fb059e115422987f69837101c1eb47f7883600a401380250fee205c50e8c7113e20cdc4808c1990ea237c62a47f78052009462d42cf98d6304408289f5000604dc0dd87f7143a2164510885d10a6286451288f3059e27c2479c029004e0fdc19b88ff1202306c48142cf90a6289442e8a1902ba01444f1800113be0c541d18c7b07be0f9c22b89f902ca30641ed88b50a6a09ac433888f00ee1edc41c82cf13b226844794c7b90a6289442e8a19187631dc5008c798bf6206a63bc02b004e31ca61dc9471292252c60dc87f10ea21dc4e88923139220e422c87f310451fde6358c11020a27d409b8c3b144a10f44fc884f14420f9c40b89b3136a21d443b89c5124a208c22c87f7183531d624d806898d7304407d815d026e04144fa8c6b144a06ec02a805113c600ac014802713be30ec50e8c7113e2216451083f7066e23fc4808903120a21fc43a887710f6274449189c9129a20e441d8459104a171433f86770582169403b864d111a26fc4b04c738aea1692638c31507460dba61dcc11026e05740158027102e26c44d9887f10ea27444a4883b0b8a19dc2d28a091402162461d4c6f87ce2092471c87911c531ae6358c6d90a62872635c855109e205c50c8a21136a21dc4928c6d13f20c741eb83df18d531b61f38c6b88b2) (ReplayFast.packedGroup 6 0x28ac48488129a2b19541b2487f8e5e349c541436580ba01841b28a9310fe19c442d8859153e1c8c551487f8cca0d94547863d10fe3454551487f9526217443f8a9f15161c943878d369a2b02743588a8f154e0d9454980970c7a1ca4391871115062a7c54b84e110aa128c25e8aab151619dc2be8cfd1042254e4a989c899fb027404d87650ede201c3e38a9a90ff15f45538a9300be018442e8853153e1e9c55587770cee20844e189d312b2274430e883719ee139468a43658d6201740308cdf0ce233f43588cdf00ba01843388aa710fe1aa431e8365154635b454b8d4b8e3a352a6b6c5870bb612f45418aa31ad71cd453943658b0e21741b28c08921b1ea441c4365953e0d9453f890d1966358c53b490d81f62a7c6b48455121935a653d8d07863a204a486c9c313a627444e489b7121a10a41ad8839046a1ea43d98705152d0d9607d842318de27244e189b713a624344e888390f521ecc54b8705103608d41bb836506b629ea43fc6b100ba018466f867110fe33f6555885310aa2a8c6b48a9e90ff2a3c358805d00c2337c338863d10fe341a4a9c9b712a6171a43fc3df151619dc419857d154e017c02e88251392270c4db89d312a625644e8861f107620dc0ae841b0f520cb45418d6b1546105c20c887f063a35146388cfd102535ae2e3871d09461c0c54b4d698e5e352e1968a829a0f2a2c5478677106615f4358805d00c2337c3388aa70c7a352c4eb89d5136e271c4da89c512b6187c0ae887f196629dc62e8d071545326e20d84290846326a6a5c83b11ba106c2118a7b14fe0c746a583d699bf337c42c8d671545349e04e80970e2e349c2704d678e6229ca6b2c72f15450cb604e80970659267e4d0899e9ac70c5c4094d6182b629ba6afc31b102530762c385da929b253460e83309abb108c41c4d5b8f6612ac6acc8d9106d166600d801f0b312eee1ab8bbb06a9224644880769aaf0e7c5394d558b0e2ef26a9c3df07b535463b488209a9f00740be8cea9a9b08443754bf797ee1d2a6a5cd01102535264088509179e0f4c31d4d4789261b9a6a2c099012e0e9c3018d349a8715f467f48b5916a0cba6a0c7650dd134fe1f688249a0f205c1c2839d1a1a29ec537811501da341a69ec58b102534ee4e78907065d34e63f5875a90ff29ec555807b00f2113c46e89d110fe270c41283df07ee0f9c53b8c7d14fd34de54b8d23150534d6076815a9a6724044124d31920220da697c099012e04741d281589a5b0c041974d2b8132025c1bb8385073a29ec537811d0bd60562694c3ab01da0eb264dca7f193629ea693c4bd152d349643f89d111b9348e04e80971a4312f42f984e09a3f17cc40d4d1d81a60cca68dc42911ba0d5468cc9d71a2f26dc486497f936e25fa68ac7a90eb62a6a689c3e1077934464aa89711221343e4a889c713492f762e38bdd0b41343604c80971a170ddc1ce815914dd342610e83369a0f026404b8079145604a409783a102b5341643c89b09a071b9c5494d0180f20174061818099ff04142e44cfd80f228ac05f812899f71ea44034cf98aea168267bc7ad106d33d62cb817e99e715d42d14cf1849a1c32677c24d0e1133b61ce881699d7143431d4c3198620cda494c9dd08b621f643e89289053322c4144ce9873204fa673c30906ad33962bf886299c70414670c41d06ad337e42d8a9e99bb1cac5394cdb8ede208a665c5ed1995242618c831b004122ae48489d3115533663d4870299af10a41ad4865938221925eacbd500ed0a7614e82998532116266ac4a30b95334e08285ca99a30c041ab4ccf8f72253a067c0cf066131ce0698c72999b0e4418183e1065d332e3948a829103220402d4cc995561eb454f4cc787ee0e44662c8251987318c40b4cc1976a26d243ac875138a32ca65fc57501a6168a65ec855153d32ee1cb881697a321d44e28bbe90c7218c5e84cb98956171a65accb5137532de4e68cb5984e168a659c3f7104932c60698330932b01dc3e2889512da265241ec423107924ee4df893a882b11bc29184a0882710540318412995f162431a4cad817a049a655c52b0a521b9a654c24b0e11329e2c785870ce132963e88ca384961c1261dc4c518753286296849c993316442618c990e06178c3e887cf024a022a64cc01f09861c0c38487d104a1325630285ef166131ee63d8c9515a21c9c59a4c958e661c9456c4c7b98f62dda647c393191b011409f4c7b96761cb456f46618cc22cdc3968ada8cc31c4c38a8ad08cbf198432f49859052270c43f898513461d2430b880e98ab12ec3814c498bd63122629c0eb0cce1702626c391102d312e25d8c3b8f9e1c0a619c7650dcd30661268370982f12642e049e3883a08d41aa49e1942a1dbc5064969894608d4385494f885220e24a4c2350e09250e43f894f0b8d24e6410890190de270a46fc7b318692376214883a91b3307c2e348b1936e254a43dcbdd0b8d21e64e9894e90cf0e9c2b0c609103501561d380238bee206a001c003143a0e740018a1d00aa205c4d98875129231dc500813113ca278401189ed008e1cc439a872b143227f450685f90ade0cb2229c5891025015607d8003143a281402a83970052009c0128817136626ec43a887b120222c419b8333027e114c4068c4a89a300a40138301186504463c186e880ab000c50e8055144a))) (q (ReplayFast.packedGroup 6 0xa8e47882a2912b23bc15141c79182071a449c8bf038d066645e81988163226c058488b913202c203bc89500ed221e449807680b7222c02d4885910a016a438c88700b50036438800c90db21b4006486990d200326d9c7171b631c7c56f4c0786fa301a64cc019193135b60218db299d7165c6754d4f803235b2697c5971a9d2186014886099071b1c6414cad808636c2650c31f1b75306e18b8c1a89a30dfc2684bff80862ffa087c037021d0bce04982f283c702440f140d9804e036206dc02701b508860148220844700a4111410d806e0432122c0390489090e01c8242896300ec2584489805612222afc0950abd035e01380d68ae317dc697405180860142019c0331941132e01f8cac8993010c26544c78086131a024c043099100f601e804881e302742b8402f805e03c207ac02f01e903ce01780f281ef00bc07b42f781360bda17dc09b05f50bf604d82fc83db02640f64047807a011a602c29118092fd60218bf4824f00fc0934129807e04a2096c03f025904ae01f812a84af010412b425180820942097c03f025d1276019849c81f300bc07c42f981360be2119c03104650956020825484a7010412944a18066128224fc033093d08be018822e846300c4118422d806208b26f0c02f1bc136362918d8c882b00cc20a4e2786b60d5c11a880d1c4b335438548618d7e1b24365800d044621844df88ca9c47019c20c4e21898a1c3270fc5070eb5387638482351c370d5468c88389c33141c3eb875a9c2f141c2ac498b9342262a70accc319b5384e21a88389c231d543744e0f865e240e4db89029c1b1da47024e0b8cee2d124c3c9c7130d26d64db89b5102d382624b86ee9c0f1e2c3ad85230dcd381640b89c51365380e0e983d69c0315f45a14dff8f0a1e1c0344dfd84fe0f526fdc1951049223644680769bf30aac1454df787fe20926fac2cd05960d526f9c1950661222602d896d111137c633b857d0b8d37be3b488229bdb0c04082837d06b234442e64deb98c225426f4c4a30bb52196432800c9107016c44188f6926726bc4994de7857e0af41aa4de5850a0f526f1c0c7066124c64e089309bc302d40ce80f69bbf082c10483d49bbb0a2c1ea4ddb89461c0a6ecc105156d375e4808822938b271c4e288229bab15ac35e4dd38f7220da6e8c28707a9373e24686e69b9b12d42ed4dcb8d3221226e4c58f1025371e1ef88229b8b1ddc4114dc38afa2d126e0c4970dcd36fe1ee83d5033e2f5a64ec7890eb91e7e3cb8c9c8f3b1e74033879e9b7b0c2421783bc9b7709341ba4db989761c22225c1d503b23022224c44b010a11226dbc4371b6b1a0441d4db3898e15242aa88069b6310ec5fa4daf85ba0a2a6d6c66f0cda01a26d5c6690cd601a26d4c06500ce10426d3c1d9089936961a58347035203ca6d1c3e7164930066008da180661baa6cfc3811b3b0c246cdc41d06a9366617f8812934b26944074c978082325a6cbc30306022c026cac5870bd216ea6c9c1d50bc5364631a863708ee14326c7c6bf0d822dfa446c9bf11193636237850c9a1f203c68785c699bb337454948a980ee043444989931151362e181832e9b0f10f41ba4d8386022f9262bc76f10412f6e1a186ea867721fc19d8a970b86027404b8a2b00fa1ac442e8a9f17b62a0c62b870f1525315e27184e1091a132a5edc33b152e1c6454f49d1813a026c3e38c56921317fc196433b86ca21fc04e809713ce018431e86550ca22a9c543857512122a0c30284e109c612dc23d84a11036362c19d494b936e252c2d0490990fe1aa45ed836510a62aac32a8aa70ca22a1c2ba85c300f6017c515807d0c7a13346c387a90f8e2a7c6c28a930d62206c19d89c9138626dc4e9894b13a2360c41c8a6f0852242219dc9e714562084659876514ee0cec3744d8393ce28ac2d185a101a611ec6c18a769b0b1ddc6c24d8b991616826c4c9b71295361e38184c7003e165428487630c760a241e988129b0b121468ac5a1176b2ed44a54bdb90ba2a6c68a8aa7153e1da4030805f0f460d9403d89e7145601f431e882110a6270c55587e913a61eb44e888390852108c53d8a7f063a29cc3938a930dd2204c382820317b525e64db89789b071bac19dc33b04522f6c4094909874a29ea457c9b7115d21fe1b28655121221fc55185ef151535fe2148d7e9b030ea440d4d7d85e21172484c6a9151621fc55183650b1e177407d85db1afa29ec553863d10ba214c55584291afe29dc484883913aa271c4e28c6f1ac629fa484ca9f0b1e1ecc54b84c3121135fe1808cb306f235da6beca8b10fe2a8c1b2863d0ca217bc5438d2f14de2a9c65e8c5d14ed32f61fb80d3071e32cc4e489b71296240c198880d0b4521fe5458d1510fe32f46be4d558bce35526bec3650b1e1aa435885dd023a33b45374cbd954e21fc31e89b3138e27141b2858f196634dc53b487f94f632f45558aa710fe2a7c04e809b0c7a0e142148817136626d44e389b7138a275c41088390eca33ea6bdc65106c935e662b8a929aef272468b8356922724ac4894cbd90fe32f2675c01d017633aa6a5c7110e3a2a4c54185e71a9535d6537811d14f535ce03c805d018303040bf4d718f123522123c81313ce28ac1234d6f80f2017418e832102fd21fe358887e9adb007426181270bc534de18a88129a4f1ea43ae490993ce) (q (ReplayFast.packedGroup 6 0xef41dd80cd037e31aa77ec0d3196937ce3c4883087d70fac6f94efb9c5e205a77cc51f17a53bde4738274819f0c0c1f580ce9deb09ac3ae4ef38b1e39b2778c3ef10460a5c1dd4eef886610c45db4e4b8612392a776c3bb077e0c440b34eeb94ee005400c801712e127ce4f988129dd3161c2de4ee7920220ea0ddc1bb0152059a772c30307da34fc411851f184a3b7c0c58195077a3b8e1988ee19206246276fc64d10e2259276ec01712b53b6e00380a3066a1b7c1114ed9802e2632268c4d113e930961818c249dab17ac76a4ed78f722e0a76ac11d06de31241b9831f064216e423680409da7031c6ca4ed18bd2180c55c4ecf8e8609d2012c027004a000c09d4ecd893216e2765cd8b07d23b261098bcc9d8f160405485c89d8b124c2dc4ec186060fb4443888d11723b0469f88230c92192c4408c2587d20a5c61288fe9d830c0c4e489c31206308c76083bc9d87163c2fb8e6c9d830c0c7488331019a059a75fc57b019a168a167c67f059d3af633f88d90f8111fe446847f176d3aee57c87b315e93ae657b87ad15f13ade068813e88ff220423f88649d6b1b1436188649d6711ec3754eb18e06130c6004eaf84120a22628c90b13aa0d5c41d80fb18a13ab62ba8b629d57107458b4ea9823a3a9e2fa84bd0bbd3a961de8e3d82ba18d223fc57908fe1682087c3571bea38f40874ea388f61bb2750ce9b04e93a7e53d8a6f0ae22a2a475c16711d609d274ecb770f5a2dd274dc5791d331b344774e9784fa1d7274ac5750b913a4e2ba88ee9d230c0c1f58e8f81aa0cc2746c019002a010272fc6eb0dce080c72f4c6b858e31aa745c54f1b193a26158822c996b32d440b4e878f7e20e2742c7c70e053a0e3d68bc29d03246c4ee4e7f872a0fa618183e89cfb1ecc5e14e7b840a1bb273cc5790af6218a73bc67301f6302273ace6b125e16162c288689ce72a5452a8bd49ce31cd459a4e6f8b0e17ac736c11d0bb939ae3668583125d39a62f585b89ccf08443744e65999a099422c4e63872a205a730c6eb0dce397e159822c9cbb2b847278b909cb70bc422c4e59823a0dba1f4c3e91caf08641974943928626c26a6c47b1a993956128801f04063002729cc1f106d394643e89dc9c9f0bc41c684589c9b227c45b4e4b885e0d5a724c6c70f7224bc4ea88369c8f15542634e4581d61702721c58b092611e2436c43308622f523b8c0d910da2282136c21b07c60bb413687709c8303ec1b74a8f82c62f32045ca8f0032005400b808a935b0bc44d64e3f860624ba44ace3302c91dc63b888949c7b229c4484e3b863e094a71cca3b1c6f24bc4ea4e35890e1682719cc5b176d38c62be85c89c5f0e6c1c88aca938f0f844e34e2d86120d52715c6a10d460062714c41d07ce11621cfc2871b7d0e261c48acd073e2ac21c4c38b07122ab26ddcb0f0ede2c2a6d0cb7d1a9f1cac5724a6b8f3e01a4533c49b0dd9298e16e82e1041d297e125870c94b70a1c6ff875c94af010c01f85de94a7075c0964a4f8aa6132251fca3f1497108c41d4a47971e1dbc5be4a438f561d2251fc8dd1601289e5138b890ede2dda018c0311b4128ee217883a946f075c0944a338e4e1cc45bc4a2f8632204a016c097005928ae5158acd07062ab2515c39907022ac2513c7690eee2dd2511cabb020a2c2250fc01f041a142c3b14a1b8b7a06ac2dc4a17863616344094a1382460dba505c46f091e27da4f3c01b0636279a503c77715e5280e1f6877713d627fe5d9882293f7010c020870c93ef1d6c4db87a6935f08144d749f38eba1ba410689ae93d7087460549e781ce274e1a58349056208ba4e3c303071a087419749c1883a0e0422c49bf8bfe206a4dbc75b05561d8a4d7c2a7045926b6184841d070208f41aa89ab97e211624d4cbb10936142c3ad49a78b22353a010ca1b0041269650389a89347280c4d349a193ee26924c9ca231345263650f89a09307289c4c94975942e26324b9c9ff130525c64f9897492db27ac4b94963942625c24afca0f12d9256e4f78962923f27ec4af408b9416256a01ec9e7123d00b6016803c808f00b402340198032022a00bc0170115005600a808a8043297c01049a9949600824d3ca470041269651d80209347299c01049a194c600824c9ca6b0041263652d80209307290c0104975946e00824b9ca2f004125c652b802092db294c0104963946600824afca3f0041256e5278020923f28ac01040818102008203fc07f0041010e02180208083010401040838106008201fc03f0041016e48f805a80ef25b403b400d92da003245dc96d1175221e4c9888690e3264c438486d932621b2368c9af0da121a64d7886892b326bc4c148cf935e233a453c9af114d227e4d7889e92ab27044c649419382258a49ec9c11279239e4e088e6919b27044664899937e2262472c9bf11c9234e4df88d2914726fc45148ef936e23ba44dc9b7113524be4e389a488d7271c235492d938e256a48bc9c7122d23064e988c09257274c4ac42a392560a8a0e3c92b038d02c649580b0923724ac48d419992e20662445c971111523f64b8895e91f725c44aa45479342151a44ac9a11129203e4d6880e91e326ac40748ef934e203a460c9a3101d22fe4d4880e8da325cc36848bd92ea1b422a3c9410a8d11ae496846a913724bc235431391fa0c4a44cc8fb0625) (ReplayFast.packedGroup 6 0x8045188a7107da0c0c2338edb1392270c4818c2310de0eec1de8f7f182206fc5db88cd1c5e3db276dc673146227b453883ed060634fc4118f5f1f1e19243258ad710e222245e988b911a23d8c48188b3102e2e841cb8aad1de62b54340867f176e3dfc4ea8917077a3b6c0b34f639232275c1de8f7f182206fc5db4ea181a632ec5f7833088cf08044f68a7107da0c0c41d89d713aa240c4588c61122e34fc7af83bb077a1904324864b15ae21c444488b911a206ec7b68ba1072e2ab474a8ea0840328c44f68a7107da0c0c5698f6315c2080461289d51efe20e460887a90f5a2b7423389c91386240c61183bb077a06fc4438077114223b44f98c0b066a028c0c38f53871e03624f9c1f3052609d2233ca3113da29c41f688231f1e1d943bb8ad715b216244f9420195a628c44f68a7107da0c0c41d89d713aa240c4588c61122e34fc4118f5f07760ef431e818b0ef21ddc76f88711112221430a8163114223444778201044621a4605833508ce031c7a98d95026a173456a4f6395a628c44f68a7107da0c0c772883b1efe30443398f631392270c4818c2307760ef40ae81bf1122233c7b68ba1072e2ab47378ad50cee30e456b4f6d8e460cbc0f9829304453d8e51889ed14e20fb44118f8f0eee2b5c56c8f631f013b961f6830313ae27544818c61122e34fc4118f5f07760ef43bc8777031621c44448edf1142234430a88ef0402088c1978335072e3d4a6acc7b5094e3562760c72315b13a8656a86871de539760fb82228da315d42e486199a0a205a1f4cef71cba1b441f484230c3130d661a89c28c330e3430c4c2587da0c0c63089171a7e208c7af8f8f077a1de4501c18b1dbd18665018c250c323a8476089211ed93b0669f864b1ebe192444488ed07da208c3b486410606308c4378ec107763dfc00282749dc722c42e546199d42280c30c4ea186060edc64889231ed9280e50183ed15223db449289231206318460588231d3308446a046198c3230967b789ce8c330fb469f8ee50cee3e3c5228ee314910fa63688a5d14322a7421186190c1217ec5618b4d07260fa230cca9d1432297430c838d07d30fb41818c251392270c4818c2310de302c19883e907760ef441c8c11042603340df82c7112201dc43488ed1d4130961f683031a7e208c324864b184a22245e9898f1d321e044f588ff184621bc1dd83bd107230440df82c7176d3a661818e7512063a6c19880cd1d9539d648c89d71f1918661c68b4d153a286452e83ed060639d44e489c31206308c4378c0b06620fa41dd83bd1072304410980c7014606fc163889100ee21a47c388ed16d609d430c8e989ceb2d3454e8a1907da34fc77286771dc62d72368cf6b07da0c0c52e8a19153a108c41d89d713aa318448b8d3f10463bc41dd83bd071a062c28f8889131e221448183ed060627ac60583310f02084c051874310d239d474d8ede84df15d41f683031a7e208c7af864b0c921ddc3b48871110a2f4c45c8bb71efe275c4ea88b111de245c1dd83bd04de059c0dd80090b9612ac3684f8f8cfa19ec1f683031a7e3d7c30986450c8e0ef45e9891b176e27747bf4ec187da0c0c611886f077a3dfc60881bf1d812f8674d86cf17c13e361dd873f10713d5e2ba80cd1ead3e2e4e1892b0c393e2648d89ce9ea7058c0af80d89def3d4c77b885915c53e16175845899630e3c6584ef79ea60c0c7c2885914ca2a945c9842307c20e3477b4f878b1219442dd4897912e1a0a7c2cf5310b23dac5c94f838a9a131a7b5c38d1ed53d4e72e8ae315c22b7c7178423185620e43d487ad15ba1c8c7a98ad89f031cbc5684f678d261a3c7464ef79dee3d9a7bfc4311efb1edc41c4c5f8f32317a7bdc6651ef3161c2dd4f77807600dc2e54f758d8e24ba7b9c55f00b625127b8c6230c3a058c0af863f17993dbe43e8f6d88463d9a7b5c4231ece394441d4f698e6a2cea732c50101e1397642f8e6508463da464889231cb93da673284231ed220e44ee887d1cbb1cc472e4f699cca1ea43d687311716271c7a98b789def249449189211206245c43783e91b160ef477b83ba9ecf0f8472d4e659722108c7318b91072a26cc4de8c9110fa39927b2c5f91ec719442c48ecc977b17b45de4e5d87c23972732ce6517213d861f888249e0f0c7c7834f5f87de3d763bd88229eb70a7c4114f598eea208a7abc10d0b913d562fa8e6c9ea71e2478dcf1b0eb93d462dc8f4f88de148c24f4f4d84ea0eea7a5c5770b413d262528f349e8f12647a2c5870bce16e27a1c5eb0b753c3678681e29e8322e447686e904220cd4066859d02ce23bc0388ecf84023b3a771c3030c7a184c6ca83bd018e3b8a79fc90306613bde6088839042606fc1638bb70f5a3bda79ecc6112153cee5d98d3e9e730e4c6584f37893216f279ac57f0b8d3cce4cf87fa9e6303ec74a4f2f89463cb62ba85c69e57047c1b74f298c16206a793c5f317793c962118e4f87c2393a791c5ff1d993c862a6850c9e1f3c3c3194f1f8f061b9a78ec9af0ec13c6e4d786e89e3303546794f178b2e0c844094f1591ca09d23c9c7930dd13c4e5c586c116f139961f08e649e230c7c4094f0f83a618e2786c88711913c2e127870c9e1313943ad4f0784920db2782c19d016a00ba781c19d0b7d3c0648b892287d70c0c1f54eff847a2e02635c3030662)))) (q (q (ReplayFast.packedGroup 6 0x16247e78cae946f02fc51b496d94de005c00c801512d94286180837906a9427e408836d06e207540944fc389c63f0c26f509d817203d284dc7ab15ed3efe1778bd49e6b34f401e446388c63cd2007c00f1f7d3d9e0078f669ec7003c7b14c5f801e317a7e6c00f1f9931d60078c749dab003c76a4e8d801e3a32535c00f14d5296e0078a5a873f003c1cf4081801e020203fc00f00fd00fe007803e8107003c0414041801e010252bc00f14ad010e007804293f7003c4fd4dad801e36b23cfc00f0f3d36ae0078daa9b7f003c6df4dff801e37fa6d2c00f1b49197e007865e9807003c6014069801e01a25ebc00f17ad1e46007879097b3003c5ec50998f521d2284bc1ad03420f6284ac52f093d423633b8836931b216442d8021211a2632849c5230a1526d64da8924a123067c0bf508f93ae0e144da508d8e62256a845c2a7051142160079084a11306840c050878faa1c32842c7a90f6627ec4b1483f8d0210b441f482b87ee20aa5e5c48709022f2a383c7c70e0d420e2e585410b91420610d8215179941fe10b8305066541f6092836e9e773cec605507b8fb23fca83cc77f20ef0fe44115075839e04a2839c67719ed0fce1f9821f066d41c608186791d29097e09e825f08b941be3588634a0db19f441d5069824a0dd23e0c67f0f8140be38780209fc3094c170902e806315f483440138f7220e2008c2e7100d003e008800f00263f84018898ca0d715bc26e50698cee1722833c0fb08360dba507c42d17a927be33b883a806300c4507872b13dd419630284dea0c715d42e550618c66155c3ad505f8fb61a74424505d836e06e441d505b86d6178a82cc0d3206d415e08e85f110d541566618bbea0a70b7c129505185e21164827c823209b3184491504b90fa396a824c7ad1ab90b2631e8820857b0b2415e504783f607c419742bd857a1162822c30d0af624ba821cfff069941060508bcca07f11f45e6503d820a3a52713cd171162389a81dc10506b540e63208824a06f15dc32085a29caf0fcc72b5035887e0f5214cc3f305320cba058c0cd01613ba62f58ee8a0670a141ee5031919e088a43ac875124540be16c875ca05b0a143b1502b85c6113a814c285087e0f72813c3f708520c041bc89d713ba240c68b887d065e0d54812c25920453b9e32086771dce32ca811c3f708b140861808379084e042c1ab4ec984323b22747c3f51d1d1fde40b87f708b5407e33f84a70b8d40763d68838a037072c0975019890221a280bc83b1822225a80ac3f71d41318e6318ba8929b034c4a68cbea0270cc448189c9196537b611e84ab1bd940463d68bfaa01f0944382500d8f7a223221bc43706ae070c41d500b81460592804c3fd1eb9341621b810106ad241e40b8d050b951b86478880f184e241c2d286e10665401e2c485be923b21c448e50058c922082801c357186f30dc1984f978aee034c7cb5001918226c27ffc3df1c090be616b82f88a371ed433f883e831f11740c784588a33146428d8cf899e73ff422d8191031a33ca7fec197032633ca7fac8111fe93fee2fa85dc9ab319fc6ac4ff987ce208a7fbc3ed1c09330666088169feb17c42ee4435886a37d441c4ff3850a1d727f8c42906a91b5e63086d710413fbe2cf83329fdb1f1c60646d7981e24bc36b85a09fd708ec5db4fe983a60f627f3c7030e121f441284fe58d861b144314fe38bde206a4ffc9ff06613f86008800f0026256c42e802100621c9c5074fdf85e227027eec64917993f6e47d8cd29fb30b345ea4fd78eee00827eac48709022f327e9c2f112b53f4646089c29f9f153c31c4f798bca3de27e6c78d0f1601a27e5c3a71f9303b41a44fc780ca018c3d24fc587be0d327e1c4750a9213227e0c4ad095e2ee27dfc40d081e01a27dec913101d3ece1588fb29f7715d4069894d0b493ee62b784e09f6f11b42644fb58afa23ba7d9c19f08313ec615583da9f5f0f5c15483dc9f5b0f9c4d64fab858607e41394fa998fa0f6c16d8df89aef10a41808d77177d3e9e1fd81e108bd3e961ab8f8d084e22327b9c82310420fec1fc851b1ee53e8e405832e9f4310f41ea4f9f8d8a0c144774bcb842e2f2a7cec3fd0efe208a7cdc6c5060a24ba7ccc3a306d93e3e01d8bd31f1d3e5e1f686411f2b0cc461085a29f271a843ef88489f23073c0934f8f8a8207145db4f8d86ae0b241ac4f818afe12942e54f6f81920c1c1984c758b7616f40d68c749edb12547a24f63802e006401f4f418cf61f0278dc7c70e093bde2ef855300a13bce24d86e69dcb19ec41b4edb8cee2d5a612c46d093923362bb861e88cf02cc017426f90b62dba100c3031dee0fb41f48a7113da28c456f84230402119c76d8c2515c2233430485ef0c0a20ec7bf883918222ab456a8ad10d0219dc3d680d300ee09bc47689c91386240c611833513e60eea76dc3ed060626cc4d888b318c221bc69f8f5f107619243258bd31ec5309665d8aad0c0e3e02233ca3113da29c456985fd0bf62ab45708cbb1dca26cc612883a840328c453883ed060608042338ae1119a20ec7bf883918221ea43d68add1db627244e1890318460eec1de81bf00ee23b44f9845518153b6e1f688230eca1ddc78d8ad8919b27b453883ed0606275c4ea890318c2245c69f88231ebe0eec1de86410c92192c3b2877710e222247a08ad888cf) (q (ReplayFast.packedGroup 6 0xa6c02d8bd312de332c34281df084e1fda665ca29011a10a4856845a97cf28a40468459084a10a4213887312de1a121b2c1f5102e26c42ba8d0b1a060d92306c3f90ef638121b2c1f519be2a9c5378817137a21f44d8887910de205403c807b00fa05a4320808b0c7a15d42e1859b14520234555832d1aae1aac30683650a26332c5db8839152e0b043d4845921520f9c2cb8be714fd0d9640a8cdf154e217c0b486490c9602344f28bd307f20d947024d6b81a60cda6b3c48910d202942d24d5782061a042e44d0b859e2aac681c8551acd0b3e43c886f059d33f62cb8be68a2728a4046842b085a2eda1b2c77f0eea2a4c54d89d114e61c7c54b41c784520d320b4c36503ea15d45378cdf154e02344f28513153e217442a8aa315560e746768cb5136626c44de80cb01a2303c630886f0b4220944108c6f08f61474150876510e22f4c45c8169038e332c54b8cfd1a05332e514808d0f822edc5eec42b0f8620e20e3c1030d02417421681c68a27144c6658a8303ea15d4537809d012e355c551833b0c0a342c27184e108f6128c5ee4d579aae205a665c73314e5144e0fa857519be2a9c4d98c0f18c21684410847b0eca1ddc681436594de337c5538365155621544298a9f15461c8c676839d152626cc63088210eca44821b2c0990c1e0d9404e81f50b8601f403c88330d4a1af433b8cdf154e15d453785131526332c551860510ba2a0c6c28a9e999728a404689e519da0e74665451399be2a9c53781f51a4629dc04c860f06ca02742e1807d00f220cc35286bd0cee15d42898aa310be33b44d990f3181e2a6c2d087831ad5144e0fa85750b86337c553807d0c0a21745418a9f1ab62a5c66e88dd106e29ec3d483150e06204c23a84c683eb29bc66f8aa7013a026403d807900fa2a2c43f81f5154617bc35e88530ce61a1c555808b0c8215dc2898a930aee19046918a7710360e8c53d88dd19bb275c4ea8d8918c233742d04c3388f630ca691c64101a632cc645cc8b206d144e66f8aa710ba2a7c3878a971a46361454141f594de07d4549839d1516337c5538a29011a01ec03c89e500fa144c33986910d0e2aac04586410aee205c665ccb5136626c4607886f0b4220dc24088948a2721fc545809d0132332c35e41f594de435443f8a8b19be2a9c514809d0132023403d807913ca01f40fa85ed0d7a19cc34886871556022c3208577102e32d44d989b101a2303c630892d10de168481c8821119a187441b883b0a263f620fac1f5150535ce2848d7483eb29bc86a807900f601f487f8a8b223a448c045858f10fe337c55381f514ee18d440983171ae507d640b89b3192231846078a29011a27941fb845119662efc241864b03e9448e66f8aa7224315dc32088171366303c88fcd6b0b41447666f8aa71452023403d807913ca01f433986910d0e2aac04586410aee205c65a89b3136203446078c61125a21bc2d090391042233430e88371076120c7ecc2a1037a14fc7ec511b8eca337c7028aa6a1ff43543b28a8b19be2a9c03d807900fa381440b83e707ee26cc53f8a7718c20c5c410864121fd4466191803ca22f0fe422c511594f6444e2148be4a2231424319510585e2117a19cc33f06721bac6008471102535be54d807b00f2017c4d989b1130e21bc41c8d5d0836326c53f8d6f02fa0f54135828b0e961d346ef86c709ca2a5c8828632a21f00f42638cf0a21b10a4621510b93ae22cc884c817220f0e6c53951059942163c1b681470251440e46181e2a203027404c91010d79359e6b38a9ea2031a1c1968a8aa1ff37240454d75850e00f2686c3851a1a0e746ba4451872e3a840698450a1fb0a6c22c50fb83be116a87ccc6118dd43de0be83daa1eb19144104dfb992231841ff8dfb066d43ce2bb8641136626c4630892d10de2084878c61d0e7a20da68ac7691a2943be3208820a1db413422d50eb82fa18e2874c92f12162f92873c57d1c6e27ba872c0bf017a204a871c0c7196943864d98ba8a1bf1d9482a50dd861608dc7f850db976e0fe45e950d98b163b1286bc4c70e0535ae23d86e69ac3056c0ac80b3025d337623d8c3310410cb61968d6b15050cb61968cdc9a17027404c86730d790cb604e8099012e0cb427084e3150e128c23d85751a16254447d8c0f1376169440b80c706ee355c6b04d0b8aea027404c80970b8e172c33980fb0d7a18f42d08c0f1366342c40b50d59aae29ba869c0ed0b753ede2708fb709c543463c584910eb6155423c50cf862e0c54866c3e71601432e3b38748a1932774863c87d08b143161b8905306dd430e00e80f2a183107418489c11e033c041dd50bf850e1d8285bc34b068e06a485b50bd862e0d1c85dc403080a01a285cc31906960d1c37486eb035214bc85bc2b500d13df61918325134118be1ed862f0ec12f3615f8f7c87e32084412877907e222024edc3a7008d07d623e859f066e0cc414f81f5060e2f3247ec8fd13b542d62c385e90b71161629881ad00d1160e2c18584a167066c0c050b185a6201a44ac92d0c3a233441d853f037a028c0c382cd110e22445db88b910d23ad40b2830f125d188e311861d037a062c44a50af94f6005c00a8019134142b641c8c1120ba0b045db50ab9656366c58a50a98e0a1c0c25b824d0085429e822830b10d1429602d89910f01428e36c8fa29f9f) (ReplayFast.packedGroup 6 0x1af43398cdf154e018403d807900fa3654063883713ae240c02e8a7b143e05a454385871ac501760b48a870b0e341a01ec099193602740b48a870bf61af4339883719be2a9c03e807b00f205a45438a6f1a8a3bac1fb805d00be106442e8a9f0132326c04e85fb0d7a20cc4eb89d5120631845e08bbf15261d943b48a9b191a170c35285891f0e16e406380e109260cc401e82ff050e18ba646c07d00f601e40b48a8714de35147758c9b15163a7c6ca83011bc5026e0308c9b02d22a1c04e809901362a2c2f28d2b0d7a19cc514cc2b106d287e775883f87ee144e1808330813720cc66f881510be1fbc5538061193605a45438a29011a01ec03c807d065a17f43558a6f073a205c4d989b1137626f4630886f178e322443e8837107220fc6b2867f0cee106c2158513111a022c4a088f50b1218cc6bd809b143e209428f864d00ae3e9c0ca8191191a0bca50fc08d13ca0f7c1fd83f907aa2f4c3b98d731535026e0b48a8719361aac6bd85890c66337c55389b110de20e42148a7b083617f4537839d1c0a0f7c6b78d7307a9018604d8a9b00c22a8c429885d1991018664d8169150e027404c80610d7a19cc1968a8b06ca34ac555881702d22a1c2c389b110de23746b4438b90aa1cbc54f406199be2a9c04d8a9b02d22a1c02f80610bfa29bc1ce8817136631841c58aab10aa2a7c3d187690e462efc4118a9314ee0f7c18b8a17102616242c58d010b5600f473d83da871705a454385fd14de0e742f28a8b102e26c443c8bc710de026c54d87a9099a01f43dc87bf0f7a359454b838b14f6204c2c6858b221d0e2e514808d085236dc1c58bb681371ea450f885d1546027404d87291af13d766b288129bc315f433b8cb89af705f46574d6585fe0c7488a4a1f953e287c55588531ac934360ca8ede943f1ea464d8169150e337c04e809900f201f4419885f0bf61af450f86a50b123e1c2dc8813016e282c88c4a1f8132326c04e86bd02d22a1c2c386871026326c0b48a8719be01f40308a1f064a16e401e8a0b8926282a1c5ca2913ca04141c58f8106ae0c2c1868864993705a46bd8a8690ff20ec19dc1c10b9105a666f8aa702d221fc2f8860715162a0c2ba8d0d136631845e68c0f09060cea5e6c3fb13a3192c412433b9a1a26f443e816910fe17c45458575179a2aac66f8aa706762a8c4d882cf10de3d740988a29011a279464d89d110e22f4c44688c90a26078c41c82c1220e1172686c33b22122a8a4e8c3f9145202344d989b118c221bc1678823111a1dfc3ba877b08562a4c54d8a9f107227443e18a96993705a419d8aa31eba337c5538131011a2794461888103c6441c1fc88171c0a26f414d887d08bd120e32484830b4121fe5e68aab06762a8c66f8aa702d2166c04e8099012e01ec03c805f00ba01f41968a8b10fe440435e808b0ce619042bb8d0d1f7e237441d8a7b023a0e840a984191bc2326a7dfc33b22162a8a686c32d1516343404c809721c6056a2b8c47b0b4d0cee5e68aab02d2337c553859b013a026404b807900fa0cec30486bd0ce63fac1d3815b01be3efc20d8429084629ec53f8571062a0db435288130c5a16541ee820900793d765e68aab085a3efc5518f5d221620ea7dfc09902d2182404b8cdf154e166c5e68aab0676027435e86731fd60e9c0ac80fb1076275c4ea88b11f7e3a545454fbf925a31847df4feb80f601e403e8eeb1fd60e9453d8a73204e23727f5c099012e01740ad8159016603da7ecc3a510353efe04c833b013a05a430486bd0ce62f3466f8aa700f601e403e85710d0e113c0458641207232cc63788cd07be29dc53f815d18f93d765e68aab02d201ec03c807d0d0219f4545887f011617c48804e3b870a0d6a709c3f91eb936161758fbe9aeb0dbc71d8372979b214c6818aa286cb027404c8a8b10fe1a4435e425f8c3a208427287650eb507d610483dc82d307d42ba8a6f19be2a9c2cd807b00f2017403e81690c961904324808b06ca2a8c429885d15562a7c5e68a7b089e30a453b825f07be0f9c53f831707ae0f540be80f3069a081401e8d0b8b2a204a12fc42907060414514808d13ca097c63088230ef62f4c53982f108b224944908d1711620b3c1ad8d571fd5097e2148383020a22b4485892312a227541ad845919fe172c8418839057a0bbc3d9825e98530e0c06983f7060230dc8894bcd86ca2a8c42e8a9f10a62aac03c807b00fa337c55381690c82022c324864b0c7a07d42ba8a6f17ce29cc6858eeb01a60fdc1008a7f063a30a45df89c91396270c39989031162267c43782cf066e355c10c8bcc9853337c55388531556217403e807b00f23bac1008a7f00ba017c20c8a9f14e6027404c87650eee2a4c61487690dd2206454d89af0c5e1af2685c3651546217454f8a73074630a640d86050e662a0a5f3c39914e50d96537839d19be2a9c0b486490c82192c0fa857514de28a404689e5102e26cc4d889bb137a21bc5e38879191221f41b28a7b020a33fc2e5908317ce0fe402d8881110a25bc7d2880b214e12b412f8071084a1a14614835a84bf023451489e511023e94185888911b62f4c7c78bb706b6077c12f824499971edc7094bcd945202344f2805b17a625145db855f0f6e2f343fd4be7902e26c443c8105210633fc66f8aa71c0a205c4de887d136221bc04689e517ce))) (q (q (ReplayFast.packedGroup 6 0x196403441a781da06940d38fc9102216ea8bcc587063a313c34885e50246049442485db0aaa3d748a882dd07ba067c0c05177871e3dba8bac2b306993b6601e80191db145ce4328bd3060a35928b8c03d1b5a1e8a8b7c429172945b62148356a2d730ac4f750bb807a42ea8b4c2b1035a105a8b3d04d1ff1459601e84dd09b2182c023516397523c5620e8f14a2c300f43c8875ca2bf176c2f185f5024d3b7601e80191db93b3e01e83710e123b3c382515d8e2e205c1ce8abf0e5e181c59b515b8aa245662c7863b00a618cc8abc1a11f01455638b8b10a2a702cc0935151887e0f5416e88489c070764701514f8e121c0c1708250a29b00f4331866700d10a263b0875b05ba0a228a5c03d002e005400c891ea2930b6c1445147807a126476686e70dd6286c29882b300d145162a684730a15450e00f85050515450601e850100d2195c0b78634a27f048c1ba513d864a0c8c4b8513b803a04a289cc7e110913e060e78f809007200c35e5137834607b289ac76915ed44ce1f38ae8a26305d41ed512f85aa201a896c4b90bb544ae3dc8af6a2530e74557512795f60e14573512587ce40e2891c8d3119544860858906a23b0fe417784589e2b26f443e89b1178e26cc48b8c6107ce0c246378ff91ebe38b41de83bb0a3e062c3b48881057a07e478a500b8c4218740df900a8243048403f511b93aa2f0a1aec42f06120d72089c11300fd44668538ae8a22b34c4410491d923a2082889c70f15f1443e15282f6a21702b40b251099aba441e4808ff8a20317bc2ed50ff90de3572879c24f0e09438e6988c56a1ab11ec68a50d185620f52865c1ff04e9429e7fc909b9202292a845c86f125620ec41b861d059a14fc4ca508194962ba283acae906122b9a80ac5250a193fae1bc8ce09f833f444104fbf964208745674fa186f20e345664f978c7618cc0d0817e9f232c9c3bb8b209f0302ec0bf4f7b8eee32cc5794f718e261c3c59d4f6395f22bd438c8aea9ebb00f400a8f629eaf2be484d8af49e6b1c543878ade9de706a420c4ed587ba08241294c37986e2f924c9c03d002e006400a89928943137c270852909413b3e0ea8bf49d630b845f34eaf824a17725f3c03d17cd3a861cb8ea0840320cc1004e9f8706444a6c1c37d1b05284e1908a128fcb00f40ce80688fc71f8c04487e49d1b15dc7b84e739016429a72bc0d31ead0fa641983e89bcf00a48404bcb80522f2a6f1c03b1f810806194820089ef13dc8684d7b86063e5a6bcc39d202935de1bc8d769ae730347584d6f942239ca6b4c6c1219535961c68e569a971e547794d458b0e3b5269dc5e51ef534ae18e8fa09a4b0a5c7674d0385b23aba02fc54d00bd3406102908a99bf02ec7c84cc989be15242714c9b807a005c00a801912c5315662a8c8c992f02ec83a4c8d807a005400c801713f530be01e8c9697cf005c7464aab845a1bb2553c3a51e512a8e3668eca953f30bc2d04a9b885e38b254bc01b04523692549c3f715170de46964a8788e2161c24e4a838646204a53fc587102529ee6078cf894ef03241994a73935e0f52537c31d087a0db250fc315023a0e841b8402f803600ba4f2c3ed13fd26d6069837d066126a61f38fde93370fdc69d491d9a4a270a484c3ed1045220e21490a08c5f2f444cd4455840a08ba200c40710610e2e48e840086cb0a1c3ae432d81da0d32029c58f00a50afe00d80f6848f1074673416988b6117c15f82f2813b0c041ac409b8f9a1c1204cc01d005d025e6998838811b0a6c150845e811710b441d407d874a04a203cc3151f3101862c78d0680bf11cc024405d8b26204a01ec169150e00f4541805d154621744848a9f15261c9c539405d82d22a1c01e8a830bf2326c04c809d0d7a340c03e807922021a9402e84bd1a962a5a02ec169150e00f454185f9013a025c270403d99be2a9c01e8a7f07ce0184551910700ba2aac40b911b1c0a26cc648805e80bb0184551910719be2a9c01e8a7f07ce05a4543808d13ca108c045805d1515022e0b48a87007a29fc0308aa3220e326c04e80990bca1af43398c2b149501ee0c8845a80bf022c53d80611546441c66f8aa7007a29fc1f38c9b02d22a1c04e809910aa2a7c3b4877715362a4c02f86bd00f61bb41088d8b14ee285c18a82291e6901ee2d58493048d017e0b48a8700f6017c03e88430d161d744d48e7b0511022e0308aa3220e337c553803d14fe022c4da8e28811700f453f8309083a0184551910719be2a9c1f3808d13ca022c5458e05102e0a6c4d989b118c2245c5e38c6f077a2f9428f818b10e223243fb81b303c5022e01e8a7f061210740308aa3220e337c5538c9b02d22a1c04e8099011a01ec03c89e500fa170c2f2858706ca1af4555885f0ce61a1c51d8c510fde022c4eb8c61122e345c6378ef11bce1cd4322864711060bca030c03d14fe214c55584230132326c04e8169150e17ec35e867310ba2a7c66f8aa707ce20ec4ee887d14e60bc4727845914ee2f9c6a28a6e80bb0cb42fe87f71c0a205c53781e1136626c44de8c6110de21f463789ef08b2147c14d8ede807b00f4555885307162a8a01ec169150e026c55185fb08aa026464d809d02d22a1c04d8aa30bf61af4339883300c201e403e803d00ba2a2c3528589106e275c68b8f5c80bb026464d809d02d22a1c04d8aa30bf6) (ReplayFast.packedGroup 6 0x38ac2f1859300fd47462848288a39f0bc4863d0c7139d473626184c5002a010a8e5c24d002e47263ef8e20a38f06940f649a58032005400b89a4a38b1cc456d4e3d98de0ef431e8e3ca387011c27051c180d2126c2dc51bf80ca068c07886bca37b1c141278c54a3771aac2dd4d6d85ee35b28dcc5fd229a16ea8dbc229069546d63ef87e11eb946ce01681589c5738ac2c885e2a36312e42f05141887a21227e5c68d22810a4e0f882c305263f2a8d7c5751a1d40363df900ca35b03a41a451ab8c8218828d4cd95216a06a42978068a34b469431a51a78b1232bc8d2c63302ea1404034512387ee0af422c832f053209647e5c2452246088a37dc4290df61b247e54ef987ee24944e489d72046116c5df8cb3053642b40c88ef8a33f1d8c4db8d02a31316542cb8962a30b1164649cc93065d441e1d28046a08317a460e4dfd881237f27e5c3f706f20c0441c89d713aa27744818d1718c221f41aa835719662efc14c8331208e065428f9040851b0aa41464f8383d2111408c81da9d6b108c2c385890b562d7c2c6858b134a20442b9918516c20f9c8c4910710721ea47c1919f16ba1eb43d98eb516b62d641848303234a2c1c577824d0746427c4df8fcb01da425415a803d0b81467e2c385ab10ba2d7a75ac76516aa20ec33e88390f5230445448a49140a3dfc3d687b3176e2d6c5ac91a516ae208c8cf89c9077a23bc0b18eb4a34b1e2c3818705228a08243b14f838b0e16245aa9107107246145b083e70b562d7c7c188391822469442e8b5ca34b1ea45448a49140a1eb48cf8b5b23233bd41dd4f838f52161c2d58b5f0b1a162c4d2830906062c1c57783a310ba2d743d687b316b62d643ad824d137e3e0c38651078ae616242c3918516c20f9c8c485ab16be16342c589a503de275463091070eca20948c8830906062c1c62e8aeea3232d54323864513aa245c63089d71512292450283bb077a23bc778826b02c61d0c4428b5b10d21d843ae86c30aa246445ab51898b0e16ac2fd8b5ea30b161c2d5885916bd391e3828e470e11422611486ec8b5746148c489bd10fa26c443789b318c2161c8d28b6321122d842d58b1d0b122d545448a49140a468e1f3842318de3fe422d84590c8a191c87e8bd3215943fe87f89c2a33f245c48d89d5139e3dfc41d8f5f104a19f4322864717a9463e2d9834c85070a0c00b50898b0e422442d8b5ca113161c8cf4d2d8e2e2d62535ca630e09299e535840d081e299a535c811069a469c2d88c5f106116ae40a85870b122d545448a49140a46244d989b118c23244437908916ae468c8d28b630b560f7c535841b078a20e4608883b10b61ea433e8b61104620943b2851f0c8e1d745ad87750f7e2f52535c815231226cc64889b110de161c8448b57234646942d583df18c216342c589a5102229ac205819f16c20f7441182051a8129ae40a9189136632444d8886f0b0e42245ab91a3234a16ac1ef8589230a16342c589a5102229ac1ee8181039e300c108820304520dd45778d2d160d16ae2c38b630b1a162c4d28589102216ac8c783d514d7081413d8a6aa31f106c41c87a9231e0f6c0e881808b57161c5b1858d0b16269440880632352106c41c883b0f5219cc42d914d16c2463c1ed81d1033616ac108820304522bbc8d5801708722a4c58351ab8b0e163440880890ad21af42fe8129075e0dc422745ab9022083c16f85ab002d463e143820916b6004c8c751a98b0e16342c589a510220f541eb8ddf05020a1c10281a102da066c5ad80170b56155c8d445ab8ad216aa8d4c6730aa620dc38687b916b116ae35e85ab0dd5469e40880ef0699469642a91a38b0e46865ae919f8e622b528cec6ed093616bc418919b881646662048068a32b13a45ea4a6780d2317c5335191a1261b9a844c587211246428c6c429160d42ce5fe875d17b20ad429387a6a113161c8ca8b630b122d548c69189136221bc4d9898718c22a245248a050b1a204442d8b6123320f7c84483db07aa074420d8181216620e4608883b03061ea4339867d23362d6c360876f18ae1efc3228611111a1d3c14a8880a337161c3ae88030bf21ca4598519999b6208c5ad87650eba1f1c3888b58a32b161c8ca519788f617028c6c587231a2d8c8cac85523231c8c5ae4d29868e34a41a6518da31226cc4c391912319464e39e8622a3231ea42c3858d0b162694104828716b61ee48c7c70516b146362c3858d0b1626941438b5b0d8209ac5fd874b16ba1dbc42d8b60a3171b0466d876f17ed46268c28816a30f1f7c42485530e1946162c3839b15a9265641c8c11132943f615090fca1bb0e0486e518387a245228c0d18115b21c7c5b951818e221cac56d458596f61cac571403d807a16124edc03d13b542de01e90b6a17b00f485e50b9807a42e2007c03d001d3d9e01e8f6698bf00f462f4fcd807a3f3263ac03d18e929ae01e8a6a94b700f452d439f807a0e7a00bc03d002d005601e8014803300f400c4e2b807a38aa6d6c03d1b591e7e01e879e995b00f46564dab807a36aa6dfc03d1b7d37fe01e8dfe993300f464c465f807a197a5ffc03d17fd300e01e8c02808f00f40234bf5807a2fd2034c03d00d12f5e01e8bd68f2300f43c84bd9807a2f62844c3db07aa074484450018aea400440b517f8f9e12ec385517d80861c2a8bdc03d0cba)) (q (ReplayFast.packedGroup 6 0x21f4727532f983e32e284dd09b18dd4cb659490ffa1fe31ba6cfc23d1b3d4cae41283e719662ba2994c3e707ee2ba2993c1191eb94c9641288211b461da46378b26a3e32b348f88b10a647163c3438632931b263440953218ce6292a98fc7a91ab94c760828e4aa6370db40a08374a63317f4869437397ce3d741b953178b2e4c0298acb2704022be2989c0bb007d44d689a8af89d573aac596530f83ae4c3a988cb2d173649b47fc530f839e18da756cead16a528ee51d8836a61b03ac8dc50618a0e4182985c3eb1dbd03060cf80c0a61346e41d64e978b1e021c74b869b0c694c1e28386890c654c161dd81bd02cd4c0e47292fea60320441ba8be725fa0102882d10515b54bfe1e083bd058a09d297ec81104920dd297dcb49168632e459752f99022298c92952f796522b845c18b911f5a2c4a110d1d504414bd620e8b10a5e70bc456c52f186122c4a977c309125d297e6468a5f13f502ce059803ea5c71a3497152ed8eb60b743b04a3ba5d61ecc5888a3b164d4bae5918a3b161940be00a8c9b002e40ba974cb0b15e60dfc19852d5a5aa0202973cb6116a22bf46398ac69d2f02143f58e96a5cb02143f552e38c6e1af40e4817ea5c31a1c60e52df96161c3c58852dd86ee381296dc42916014b661f683c0a5af177c0598a56a5ab0a0c3ae4e9782de05e474b8068a5a718cc80d86389d2f3a5c03f52d1a4660d3283acd9720e94b3e408837506da0e8451b52cd885e2c1280dc1d32465279e0ad89e72036055a965c5e510d54b262118b20a58f108c59152c59e9e127c2968632a587108c59552c188462c9295fc21d15f9315e94c882518ae368a95ed2bd0f661eb45bf52bd97021ee45c452bb84fe1d8295cc813064a0c8c52b52b799be178295acb6115fa2c546c18ac6a44b1a649125295862e4a52959d23d04fe4ac63ae8761255f141c3f552ad83aa3d72955cb0f0ed22c42951cc6119664a8a312c6250eb6155c3f5440b8b2a0074284840aa553195c03452a796a215d45b052a586320c6c52b52a395f2354457b52a186063a8294fc1ab035a0d3294ecb1d020a2aca94dcb1b16a608045765261874249827c4c1d503a201fc19080c49a7f0fb469f8f8907754a666378b20a52f0c7c1908082881718ec0d081d102fd0f166f9840908160f1403485230ec14a5685d834ca5272c4456f902715f14a460e8807f0b2e18d2947cf3f13ad4a3667e92650c654a2e00a854f21d7165c8755289a08e448a8fccb2917162e5c5c891f915f54a1e5a0871d170d49be917857524dd4a1693f820125072c8c940cacf0e362c9a93fcaf915961c6c57a51fd860647f293ec7e919193ae675c8afea4f7148c237849ca4f32c8c3d98b26a4ef2ca45cc820115f549d65948afb06060ef2939cb2b1736080457e5271963a0804577521796ba485c2e7526f8ed22d6a4f4c02513d149b65c787691729344e1818d12a4d72d3c5948b8b16be2e0c57d83030aea38de3638e3700250ee61dc89f8a4d32d4c5968aff15922e641818d78a4cf022422352659b1a11bc0415263a3de177a930c31506953efe7df8ae8a4bf179492f512ba2562bd292fc5dd183a3d7409184bf0085497623684c6a4b70054010525987220de458952578d3a18cc92ac5950b2e020a919c0b52465494e2ca8597010149465138822a49f01940338416a49b0fdc5794ded97022b7c59d8b11158637b45ae524b83b207446575243944e490c5bd524986460b7c923c281041d491621f8441002d490e5c68767172549065be8723172948fe3958ad4a47b0b8c16d875ca4770f9c6f7523983b2074431b5237888a110c00b5235810e02242265233833a05fa43bc30310ed48c6105881282b3055c0ac81a301ed48be5a6857516b948b65a586c7169148ae5cb922995c61c7c5c2522798e62b0a912c58f0bb5488e58e85751635488634e86369daf3b5c5c5521f96ea1ee45b9521d8e322cd290dcb7b170a1c54571521995ca2df438a8b86a42f2e042558b3a9b1f363c5ba86c716e5485656f8b770e562e42909c40b00d114a6294849ca42316ac766520f82ea06a41ed502fa05e257a898d0bb226148360ea81cf07b9482e5c2864116cd44462ca9110a3bf005c8ef4fcf8b123f3c6c68638a41333e42d0857716a9481e2fc9146a40b0c4446052038faa2122900c81306320c6c02145eb8bd6434a774c0ed1dd12a3e0af8a8ea3e30e6c72d51ed85be09424c6c321063e26328f1c4450d2e21228e6c1d3063a0f7470182a9051538ae71591cb8d461a844238843191a1a8c35091cb049e473418f91ef0e194736127837523c6176452f51cb86420054127913e9c5738ac00d91db2396110c22291cca397476c19088490e0244fa715d1cb109244e48f68ca123de178c715881100820dd28e5c443088a21148e591cd191a020c8f891ff86d61c328fec3ed121247ee7c483bca3f30fb46f7512d8bce44b28fbc443088a00628fac6ab23e71aa42dc51f1803212fc71551ef8986010a8f6c1252369478e8348375227e46d48f1803ea0d3111483451eb87ee116a8f4c02d02a5479e2628cad087210ec64651e59d621c228f1c4c30e194786272861ca3bf005400c8982a3bb155c0ec82e3002d3ade0f08eb6a3b7048c2c985e2a3b33d741b851d78f9e1f447ae51d5919e22128e9c6a3024a11140428ca10e02) (ReplayFast.packedGroup 6 0x517c8abc63322ae18eaa44c105070e0d629f6c30f27d950be06a942ea00704240669002a90f50f497888eea3f70c241f38ff9083a47eaa1ed1e3287a2122749ce9316bd52163cd82270dd9520e5c0922f1712515c57c5481999a2bdaa3fcb8128fb2c446cf8adea8f72dfc5878d9f15b951e662f88310dda0ac4208547796b62f945605475870a2c3a933c08724cd51ce2218848a8e30ac40cf806891d7116422d82bb036623aaa37c41d215d51b63988adca8d70e8409454698ed2290aa33c087010a1f9aa32c5f1024d518e591871d1631518646281e2a8b73f343a9865728b5517e358886a9c3f1f6c70f545da5523f2c319545b82de18daa2cc1eb0d79515e3639410a2b715548ad4ceb817633ac31d85250c6951561538bcea44b12e49125453845201fa521c6c7148526de28389b6a8a3141c4fb544f8eee3fe2a26c6350d7a3e040f58cde9faf208441283e71f21257e00a80171fae257a977d22f25de2c42a25c7e710915126032853119e9511e5a88b61197e2bf2a1fd43f1705511622093b500fd50de5918b0d07ce50daa21c5250c7551063ae8d010dd9259e2838966a87f367c5894ef587ce318448b8ff907761d9477a543d88863b62a1dc39513d550e600b801912bd50de18483bca86b3fe45905433887e0e7c0405431936631847fc89b318c22efc574488f82ce223c17950618a1241828c1c117007d211e42391830c7550be0668bcaa5a706d40f15007a5a6401a494c92900252eee1c2842717753f3e7828fcea85b09fc87b542b82fa020aa14c0eb1f0d509e6ae894f160150963c88830a8470e4457a542188460f8418193d0a34f13e427e84c892cf26dc8d3464f80b6259c327541f86fe3342952c287041d37366e692a4a83b1c3c5a6541b8e1e2d72a0cc60121a5481673c920510c54d961919364a82f12b4235541586460f6aa09c2db07ad504618188c099eb18cc67a8636a81f15d4582540d91ca3eaaa05c3e107221162a04caf707da2c92a03c0830a1950167ce8880a3a3007c8e854038a1226daa00c1bf112d4ffe6378b1aa7fb140485f53fb835601a29fcd1310a021d82898c317226201a29fbc17b1f5e4a2a1cfc323073d4ed619293b4a7eb272477c93f38856283a9f8c43b08723b62865c3bf21960ef28d3d17b234d4fbe18b90bb27d14fb61888de2a4270244049845c9dbb005476e4dfda7d237f490953eb801e20c27b0c64b1ec14fa61eb83d502ea4f9e13f806880f726f443e89b318c20fec03d8824a22f10ac41c42ed85da445a9f2c51d104127461ff89d0a75b16242fc93ac88ab0a9c22a4a0f979a283a9f1c64b1ffa20929f0c1c9033607b29efc39b073a2ab29eecb230f722c9232fd3dd0456197c6f953dd85621e24114800f0a020a229edcd5d16354f666ae8ae8a7af021c3468d90a7ab262c4ec53d38c96192444052afa55e1d7208ac115007d4f3e5c2939797261ecc9cb52b18f662c327f0cfe1279e09249584beb992231844848c0b0eca2faa8c4d1891abe258a9e8c91913ae349e1dd883904d6349a09ec1c302794f3e1048fe083730fb418183ba827b06e409e53cd83c22f529e5c58f1a6d4f268d2863710221d5c1ed53c7907620dc9ae87b326b54f1695e88389ec72efc7b1534fa69e2e62945d17b195d495e9458cfc8a07140c92b53c389ca1d429e0c43b0872005a87bc32521ed4efe200822b0cbd043e21b810ea77b165428484790eb615549a353bba17e0a1c10785070eba0b843f553b9927220e29d2c31702fa4e9467e53b78b2a18d4319817509fa01a29dac17d19fa3ebc9544fb39f660f729d9cc611bdd3b6600a8ed89efb0c747be4ff38f963fca6f2d23d1bc94aa632992a8a7630c047f850d1a1a208b29d7c77520ed4eb632885b8a7570ff47ac53a984564a52281c50301054e9e2818018a74b18ec29290bb274731f41ed82db05154e861fc87751c094e7e1588418a73b163c31d817d04f609e402184bf27314e6e35885daa733165400c817b0c754e5e9618838934f176c2f889a6a72b0fdc57d539388463aaa9c8c8110c523eba9c7c6b124494e3685d831726654e2e569823d16094e266598af6a6fb4a5418b82a726f94e1e021803f0bc14e0e1f38b2ca4cb18ec9c18faf064a49929c2cad30e4e2d1a9c1c32304f60f72968c6890d1a0062848d09125a14e062118b1ca6ff107459051999062123c8cc537da1760f529bdc83b26ea33dc9ae537991ba2c2a9bbc57519712e961c28ba4a6eb237458750618b2a3c3c83092ed00314dce6e98adc9ba30c8c6e8535386464d4a9b8cadb0f722b729b7d2bd106d4db62148b0ea6d705ec1ee5369864a204a9b3c323248e092c00b536584f6083a9b1cb110e4e2b329b0cb8715ca1c845a04bf78ed22fdc6f752bfa57e2b8a9afc081010601fc93e535da2de2c429adc42916194d665ad8c7315814d5e5c0935587ee37ba9a9c28707b94d4600b8249248d4d3e2148b12a69b05ec3468636a697494c1455247a48e005a9a4d0bf01064d1e3ad92ed0fd54d169878128a6870204041807f205d4d063878b20a67f3eb45cd533d84022bca99dc24f06d94ce638a8ae4a66f318499252338b124b4c7e78d8d010e48ca69cd2ed20c234e27d6cb2d170e2e545728fad162d4cd610388129bdb37b457c49ad87ce26b45825333869a0d1c1d380f2a663))))) (q (q (q (ReplayFast.packedGroup 6 0x50ca970c6f129414b6618192d8a50b1794970440b881644427c1c6971f0546a615a91a8a25b161c89651718a6245c28dbc3b12725450e18c91b6a27b02248a140c18792030251bc317227917562ea8a36a12711bc849403d856a00f2941c0910126117a90ec7890dd142e605192fe9eff3dfc374506f87c22a2a193c859064d3a062118d5d1d02344a7f5c59518013d5e97789d49bb32e1c6e6c71b15c9257e11586e88ac337645a143278ac2163c2f783271b9a52421afc71b16190c9e2b085ef1036163c2ee832706be204a193c5610b1e17bc2ee80fb12be217442991011eae524440980bd064e081c37586e909a61e34954944c9eaf41d499f92731eae2ba45938b01164a1da46bb4f57a57a35747ab910913ae3fac9554dcd9b9a204a801d0030e421c6456f500396761c6c5684fd39fa62c52672c5270dcd16062c08ce49d4b08a485c4c378a5a1b9a44dc0d306fa30da2b0c56116562e1444d885317362174a528d5d13ae345c7e98ea516293f4e6cf8ae2913715845c28b6116a22cac57e830307c2217444d94d7158e32c447f886f10a64e5c5cd489b96562bf41f0830316a215d45c28a65162a214c20e837920062e6c9cb83e913ae277448188ef10fa362c14c88608ac3226c2b08ea587460c54a6b8da5103651c4837456190ba4a0c4af889b10a6217490e933f084615845868b8115b60c244d4892312423bd4437890c8ac33a941bb856114553a9621183e728023a942cb8595250a108c1f38d5d2212275c4ee87651a2e21f4374947d08b208a47e954018846202c1849497159a1ecc17890c91ab93a962118ea5250b1ea43d98ef5121651f2752c3e71d494876a6894d3141e48bc756926f2779283ea698a0f257a357488489d725560c2490e4a0f962e2e3c98883092801226e4af885d10a64a14a6b94c111362acc4fc8a7d16462c6c51e8b2d15d22c9c1c783f712e227244eb8ef9196640243e0842b0c92283a4b8c0d31b12240c6398d4d066d226e1f3885312be4a14a6b94c110ba515c78b94d915ea2be457689f1146a29d457f8aaf0f6615d46ae910921fe275c3b287790ef618f43258d890dce1ba4440911108f625c42d281ef040a032c4318761095a1b24272889aa9b3535c1008c3386062d4c6198ac8a9af18247ec5457a9a2534c7ab9457245e3ab493794a12211515ea69820128ad535637494c784222a2a752cd5d21fe275431e89171d493eb61008faca50b217442992849eaf2be457f8f57298e2bdaa69cb8716fe2e0495e94c6a8af4c445c79457138553465a48b53169a2d2ca4594c78ed24422942d285267d53065a18b1d140a2a245248aef16c6528c55c4f1d8f061b9c374927b1e39528e21194d0a8f70de41c18aaea86f49ec3734c3381a60e3c7dd8c3313c950063638fd0a43b345c47786c728f5432e1148c009eff49ec761d2ed1a021d8274bc3a71e5133d6933884892bf257c5c28b7b10ba1c3c5c9495fa43a214c42e858f29823b0c5068b7316ee2a445a383e716fa528c96490ff2212357431e864b0c921d9451387690ef62754888930719ea222448b8e9712be18d447682b902ba432a761d21d292248742c785ef0bba44042e1885d0c1e12d4a638b8116921ddc7fc89c310de308c4298b87258e3dfc7618123157e258c54a8a55142253445178af49eff2e1c9638b81152a29549e394371efe3044a0054c790ba3cd2a4cc30906f2531a99cc71515bd487642e94cd29322dcc5bb8b572672181490e53398aea2dcc59083e710ba2ddc5488a0d0c1e214c5be94a3259220e488490ff13ae27543bc877b0c96245c4388889117223b412093391615090668b83091b7a23bc1dd81bb1a4a09041ae549990ba5264a60d3411645526642e949929822e043928b36a983526442e8f70a933217430294c129322e047ec87771ff2273c43e94cf961a26a456d5499a98218147ec9498a983533442e94cf1422295454a8b8116b22afc3bb83e71046272468b8ce3161a214c5c392c729a22bd41d194c0a9a30f9c18194c499c70c241c18ce2a99f181442e949910a64ce640d83a32671526635f885d2931533642e94cba83a2d22501cef114060ef27dec3091f7a367aa0ed41d168d53264778ef8a98f3be47f5cd171fd553161c780d329873cfc77c54c19b4a34daa5fc309125e242c74f54bd86f23142a5dc5752973292c71f89d4a8e303cc1a4834b249e51c284fc2b100d1369618a85970b2a427ca4a8da481e702d40ce80f2a96f1c8456c54b596ae1c9c56a54b395e652c63938acaa95f0f8460354ad85e24612a55c9a9161926ae4d590a0a94f178c8ed803ea67352a49a094a726722df2a54d3151729529e387933ca94b2e4c3d98b9aa9472ddc3d98b7ca5cb021c9725447a88e2b1aa50d2bd0f562e3aa4fc5890ca252762fd85b8935b26b458d5441802e496a54bc319152d4ef63d9910885131bb49de822b04520a24283944124a6357c04054418fd65102a4dc2ad055e0d3267ac06500ce1404329945d19e9526638794969f330c547f08c131f32075491e844ca8730054a1c549795be2c44977890b1b3d26b65a689ad15a54d069a08b2693cf03b41d3860313cd03de32b80f6a92b080c0205493803a049a966d2cd163552462f7948f8b1e21ac2ed805f22ad52368958afea43f487c5be548b96961ee45a9545fa646) (q (ReplayFast.packedGroup 6 0x535c6d2496f8c0a206a120c24112de21645c2496f96e60c9c3458b870ce6429c3bb896b90ba2e02120c9a310b209045ab885d28350906193868b140619cc307857512d6202c35f8d8f16f62df45488a0d07ce426c853842314961924325876513ae275463089171de20eec440826b10a223943b082410c5634dc585496b940615d4193868b0d121a34339885d12d632dc52589d711620e8c817896f05be3cc46094cb7864e1a2c619cb7d0e1e2e524b5c96b186625cc3878b0a98672e6c5be8b1707ce1ddc1848fd11045280e42e941c93470c9c34586890d1a19cc4f88a7515ea2bb47758aff0572108c4d1880b0d8e1b2c42c885d15fa2be475d83e72136429c41e877b0c92192c4ea8881122e23947a649a3864e1a2c57f868d0d123bac15c8aef15ea19cc576857514ea27c4840897313ae2b9c458937715d62a9c55788b111de171c6ab93ec92e70c2471c496f862a3c1c929881292d72e547ab93c6927f2af45858cff1a22338a23fc71b15c511ae177847f0d162e645948b4f16be15d45c1867308d61afc36486cb127e216c100493f9732108c1f0830314c22a8450e8b97214e426c525851f0c96275c4ea890318c2245c77888be88d752e45cc42ef88fe19cc345846b10160bbc59186bf0d921b2c42c8b2b165a2c6c53e89f9147a217459387b3106e275c4ea890318c20fdc5df8bcd1966402428f88be85df216417746fb96fa1e245c742ef90161a2c344868d0ce6183c4b582ef14222a5464d8b87170a0ae4963909b214e20ec324864b13aa318448b8ef10372172644488ed1a490bbe30786730d1625ac404868906521afc36385c90df60bbc525896f13ae22c449f8b6126ee2cfa49fca4b13aa31847fc87650dce49ec9a38b8916b6356c59c42ef92d62d8c5348b95144a2aa45cd8b4126ee0bbc4a88c6117991bee37d896f1e3a4b045ad893f167125be9648b57166a24fe41d8c1f26ed1bee5be8f1d171d172635f868b10ba08045b18b9b16fa0f846198aa71f5913d637d8ff088d711fc345867308d62d245ac8b2329762e1a235c47f0d161a2434686730b922c74911914b165a2c6c3078859057229f44fc8a3d165625bc58c84ab26ee46bc75e895111620c141838c0f13ae120c41d8dd3085a21cc5db893f10ca13d423e846a92df2cac1fb83290c0a217459393410f6620dc4eb88ef20ea535c40d8ab306ee25c22e4c85908fe1a2c33983030c1e25ac2e48a8916c628145248b612136108c1f086490c96292c4eb89d5120623bc63089170af615e42ce8ef107760cd444281f310d123c66588ac88b9315d418185c907da23c4460892f11f6270c47f89d526ee3fe43b2896f10ba52e45ca877719622df45648aa729aa2c5a4b7ca4b168125ae1818a8514022d4c5a883e12136108c8538a4b0a3e275463089171405246e65f8ac88ee3005400c877091bf005400c801712e5203e1c78ab08ee3005c4d146f586f22a2c19882170ee117265b094bb173511fe193832908fe216c42792768a7327546ae447f864e203c5cb832717061b1c5c586cb0d921afc5948b5f169e15d45308aa1143a183c23f8b9105de03543258cb717990bbe36586c90d8e1afc2ba85c90ef60bbc7af89c91396270c458899f18461bd42e585c70a724ef446f45398a8a14e43fd48df83861a144b5896f18b621cc0dd841f1a2517261f083030b92192445f891b11fe108c46f45c987c20c0c2ba8cb31392270c6c488b118463afc43488b711d24bfc0dd8167037e172248dc3e1060615d445f8871110223fc48188b911ca218c611887913924bfc0dd8ec721064f4223fc32716f22ca45af8b4f0aea2e0c5308aa1143a1e0c42a8b991d7a50846c48903123611fc06a864b0b4511fe1f08303117e192487f8ebf21361f0c340847e92371e0c1938b2910aa2e64a1089030606359457048bf9102221443188cf019a0cc419a838d0445229645c81ba901f0c9c5a78b29172e0c0c5af8575125e254445f8981101e246c46089c311de0f845c18a6115422874194860f104631bc5e687650a3e49ac3f79355178240248fc8bd310e2220444288a511722394499942119724f44257854521061bfc0dd92d903f24bfa65cc3030aea24bc4a88cb91a1d4f461f0882318de147c181945b037e395e2108d129a1f0c0c2ba892f12a2203c48d88c1128e343c74a84ad0376122468985a50842107472b526b864e2ca41f08b4f16be15d418188c11386208c3b288ef065251c45cc842327a249aaa38c8551721516e342896b12de2f4c439841f1de1515e06a85a2848310bc12048958aee2252a26c3f729890fc67af83f0878b1e241e2489b8602226a6d2c58f1b49269e2c889a6a39b07648e651ab8aee46aa058c30701614b863f792e0a35300f48d4513f864244fa44ac027112931ae2a28c6a9ee702547b95433885252629bdc83326f54b8e9a692e28df700e437d50ad812642b24d5c379135534fe1818d3ea2c70e148b14ebd895e3af24d3c4c3134d4e8e18b93a2a4bf161c92f502f803240ba859c2872165473604291cca37f06ac8df4fa9862e3ea21f4c32907d150a6346945aa6fb019c9be52338b6e48ca937c59b24dd4a460ec9290a62f165498b5351863e4d42923c323248d500600f914ea2b31a648ac5179887a45e24f2c30313c902c62bd80b0a72f17f4a1453938fba) (ReplayFast.packedGroup 6 0x1814346817b276a04ac0ed86b50d764f5c9a68497234e13629a5d26505de1a249b252658d1a53aa857c859296e181493290af01125414a79801d064a05f4a098faf07ba106403292a90a1a4d2aa79d50b06460a041ea83dd1c7205d4a79550581120a14a8282e12a12542c64fc325193d5426a848dd0aa1739842468080aa0b0a146df83252a0954261918e39248d5416142839f0ec639842378080a15f2a9c12b860510b249948578689276a256c9b2c50727da195ca7d92a892b754244ad9505091a125c3729365010554163758e61135e54124adc6e70dd212344d7895b07a95426a8486eb0dce4a049cf5509891a125c4ad80831c721ba49b2d3650f4538e64d78e39273d42be00c80171dd6477c64d8015215e3b747d0802108520c0411e95078f66386a932c68d02f653ac0f494e725524e4493294eea96f2174a5546618cc252dc59a534b85020f2c9a58638aa0b0c8c1ea43c7a1760f1c01e85270c6d4cce18b8c7d07aa05d40be8455266552dea5b8b729b4b2d246d28aec9baf375c41d538d85664e32a81c17b19fa4d349eb86fd0eb954062148dbaa9ff2dec59f872d15c553f617b82a5055e0f524d2d2a9276d25b600f8e608ee333f41408279276e0202177c993134a1dc48ef90af12da30a4775424185de0902a7dc27f1f9a1d82a7cd4ef0dce149c034540fa81e2c1a2e4c5c916b126d618089b4a7db444467e934927da18daa7bc22b271953d695491a49e63142488892a9007a4aea03ec31d07ba0a0410489ad00fa3cc2389cb8716821c4c5be4f63907227546308f62a8b70c746858a83268605f49da863b0a0e516aa79d4170dd14c062ca9255260153c682e845aa60300fc98054ef8dd60acc3734f71970e3dc45be494fa57a253aa73c17b29ce4d3291cd4e902f633f491c863525221bf440890b307b539960e680872472399435e52dfa5be2c32a76c30106f2404aa75d4e902f64ed49a9807ea9d302140438cb6a9cf1af429093d6a9cb05ec042831d087626b41ee8faf276a0f5c08c92a9276e4d1403f86fd04124f5c03c8065083147665f391d8a2272bd48898af2a9c7019403187a6a917522c5a44bd5942a296454c8bd4a9c328345288a9117a9537e29887a2a9bb010c01f85e2a9b708cc53154d986fa34729e8c11d074a4f4472c4fd39fa62caaa6acb850e262deaa69cd8d0ddd504ea0983da94af17742ed8117096a2a0c52b54d18ede2bdaa64c1251eb95306a60935b10755316180944ca983374c9ba547fa8fe2c9aa5dc3e1196152e66098c2f18e152ae8018b8115b61ccc59b50158c76405431a54a197261c9c57154999e6a5262619cc33170d52665c094978e4e2b6aa48c37907022b2a668c37919a1256e192832312b551f62368e60a8b710e421d902ea88b0ac41194fe1850e3f8485f875d1e62141c17187eaa8430acc119541d8b1e176c02f8632a83734cc9e35417856a10629e8cc2f06e113de9e884f6a7db05d47e644f78f16140427b9255268d4f463c593fca033362447785a1061a0c2c80c53bf861a21a269ccd39170d4ef65b98b7727631c6c56c53a585ee201a687ca0f002e491468753938f2a37024b1cb49169a1c6c569495b8042256c38d8962a31346241149340a503019494053418dd21bac297938d2503018c3d151898b2e1654010895b0e364622935c31704524a92529c317274a05f452993a3068203128d7c0630456300a6e6d0bb00d205d49d14d399b9a2e52312c3a7205113de3c5850125da4d1c69c862509ee18ec0be9348a0530c5c85d90bd069208ac07480689f5b1e2c8984f998f124efc3744d8797ce00647ae90af1efa361a423c76324aa211a7abcfaf05153d3621282eb08b93cc618e836c9e3b2c545538b3e9dab2d045538b169d8f042404e4e3982ea0f7227ac30106f213d445d4da595a60e34582938b2761367e630882a9acb11046874a0f941e0c940be90289a1f05ec9a980850d3e511465bc5092731283e3ee82852726280e2848762935b0c7476a8374934720ec41b841b12e71ea41cf48bb860210a41bc94c88dfb1424143807e8b93506c5ab424184820d76591885d25010a261d1896e84830c9c34586731346090442c8289170e2e1421190a710761d944ee887d10ba2e04a698adb1f3252aa144ca03051221741938673196e1a2c52589d5122e318440586890d1a46dc4d6835d151228145b089a518de3fe41f38bcd1de20ae432485c907750d76339868b1496275c68b86c710121a244b98fd3236e19cc52589d513ae22c468b891718c2202c77888090ce6183c6378ff907ce2f3477a863d0c921d941dd83bd0fd641849a386e902ba0ae43158501045608a46928069010223b447280e3013e0c6c06288bb01f6059c2e7806b0dfa22041ae89f492e7283c5c64289996e0c9c34586890ce6217452589d713aa22c46308973074625bc6878d6526ee2d845ae83e71ff237bc3b2828916b5359659d8b3f07ce3fe46f7876516720a26144927b268d343e5a68cb98e322cba4b9c85d064e19cc65b868b1496275c68b8689135a25cc5838d9f15a925ce65c857514962754630897325de24bc4fa8a7914722c54188830f18de3fe45e68f5f0c921d9444286e7268e21a423d84e5282d32e62ba8a4b13aa31844b98b1525563fe24d6c9ad16a132de193868b10ba4cfc501c3a31a6e))) (q (q (ReplayFast.packedGroup 6 0x34bc67e4e2380ca388a898d027107143de28387d717f943ae2a8854d19e142be13d83da9a5f510c6974e5b9cb62b92817c5950b2e01027f0c80f185e2fd43824f7185c61fa27b1c74927aa20e2020c04100861c22798c6330c6a05ec40784730085385e25d91649b9b006400b94dc9aff35fc5ca4da595e60c045854d7f95ca33963938b7c98674ed4a75907b0032297e00b804314bd2fce384870305c21fa2545c39f0fb2005a52fd1e514bd25ce25b940092b71eb45a5494f8852386a49cc705049608249b58c8c901f1c2475887028fd74d04114935e8967131c2598c008e2715442a687028dfb1c142aa87088b9337cc27bc6e7092e466a259d4950e110c9e31b8d910a463392030c85300c10beea3d880e80fb019c32991a480c301f434383270b1e21746b18060848337fc3af406180fa1a1c193858f2202018425a93691506010a030c07d0d0e0c9c42c82410bde507431e84b300c24b7c17d8f7108522fca259c07d0d0e0c9c2c7910100be18ec0be85ef283a4aa49ce885904822a0ca2d934325be2f3c3b187650f520bec38984291ec50beea6a8b3e8483163c34391011506090425a9369008509062c78a830d0e44042f7941d00be4aa431d817d270e11b4a77407d902a090442e807d055752649de407d80fa172417d84b3296e2164545928109ee42ec3d194f7055643da27bd4b700fa172417d84b31516194c29390eb127112ce42c84f709661bf485d87a700c650b49c646fd8ca614049a6902b089e0b6c3b144f789ee12cc3c692a922620a143ab934d089d12ce91e92b309664fe422792a90b2e1bf49a642fb8b9201f43f5933307be101c85d840325be486c17d9251138621bc4a78d3885f7194c90d850121d6256c3b28c3325be10a417d88230ce6270c9db886f268625cc41c495b8a0243ac9fe906126851fae2e4807d296e1fac4ad4a8b8dd21b9c114822b092e3732529cb8112ea2e224d6c71b15b925d6363874a92b70c5c74b896f1272006c2cb817d1f5e294a49cc859062e462440947eb89ee4fba2e4c07d051252da264d4a116f512ce91e92b3089e4aa434691a485f710a46eb407d80fa106c26482fb10b224e217dc07d0966132420d885925be532c71c92190b9215d44d687eb12ea0bec75d8bbf06020fdc4e489031a2e23bc545895b0d7e087456d49758eca48f23f5c6730aea486420d844f010e1fac91c863d255209fc4ba82fb10423aec4e489cf060235fca4883f71b12240c68b887d13fe0cbc01b8cf912b6484ca1749758eca1d72264c4b300fa106ca5b860510b238e4798897517e64f1431e89d713aa4a4c70b8d1718c2113c6d2935701120b6c7f0882307be43dca85801f24921324531822702ea01a42b5849709b13f8695591350ed249bc50a8a59153213d2798cb87172a2c5c57f8ae507ee0bc411e89aa92eb106c4ba82e305b648f43b187650f1a3f3428492a902ea298c1ef8dd7104619cc4e489c3139e4694481886f10fa494c41c896f24923aec1bb82111e6125d627b841b089e095c043868d02f653a43f589750eca1e34954945d27da4f2494888110eae0f7c4b7820f10460ddc10889c91386273c481886f10fa20e475d8f319516408c58882f1159938e65c28b9b162a2bf457194a529220c0411e8e1a9c2f1a340e694e69a172d4c5b18b1715fe2b241fb889a97e74f1495189d494c7504c87b8323010125d634692b32552540a259c07d083610ec21c885912ea40bc34484b3127324e461944b3887610e4817831d0836342ca2d85070966165c92a836126920a1ca10820e92eb52dca6b88590c0a01f421c843b0836298c6a48d39008e4f144ea8c6112ea208431e925717e61a242b284e10d7a15349f0863697e700645f9497593aa31844eb8d89226a25d42b284e308f6385c3b48b4d244e2d7270bd359169525d600c8017002a00849aa89749a932e1423fc47f1725298e18e8d0b1e2e298c3c692a917e61a2428393ec97e7326c00b8edd0e360082531c6e9269226bc9574939a4864af417d921a8967516c283925517fa3f843d487652436486417dc83913aa318441183f705df52cc57c407d85f60bbc03e885929964b7c90d9219085217242ba89ad0ce624e425949ada5be486c21493c713ae4a4c68b895b0eee1c3c6eb83f715e9256e5b98a0d14a22a4427a8af292730a149da89391ba20f549a18509222235243b1863d0eca1ea49dc4939a76a0a1449c92a9007a4e445e7895a92734ed48888bf3010238e4531839e85f70bbc03e94b710b2532c96f82572436486421485c90aea0bec259cd8f278a275c94988ef060252ca17dc2fb24ca40bc34493b509660c8c6e882871c72083a259c5650d124d0c11884b32222385c798863d25521ea413f82b710721d9449c42ef80fa52dc177808529ae26b478b8128935b021404493171a0d256e541808085df181418e94d710b24c0481786890aca4ed409489ad06ea05d49f082531bbe106435e9391150501f6a5b860510b242bc023807d01123edc35986ad19fa53ca03ed0af10b252dc03e934b04ae469c1778689276a256a9a5c85926024d2c9da868900294d2e42c93010c0a341c09489ad262e4f84314862d0aca1af2980c68d29c901f6857885909ee49949a58d07063a165c98093e900fa38e40ba8fcd27754d5e57a935716fd4d969409416a34f) (ReplayFast.packedGroup 6 0x153435e814909b54e462a68473202940d6a3393908ee31dc481a53c9888205ec7d7537f971a1b045bd462996164dfc31453bb808e13729dbcaf715f237bc57e53b19aca3b629d3cb93273b1c5c5c2539183a221229c6c581125d2ffe5c08b2317fe2c329c3c71d0e3e2b429b5caf5170a50c4626536985a2201a9afcf5f209a4472962c3a106dd1a6638b8698817702ec42992c5167a2e0c38c9470a6832dfc965c71717114b1605d885525964b1459b52cb8176215438e872f17014b1638b8b3aa50b089c37451db8e22476a922cc5f00d220c415886e89e633cc45b991db8e3a2cd2798c7110e522cda5d3c391174d2ffe5088a9522c62e1234cc71d16750d9e38b872f166d02ee1b380bb0d3219449018589178a18d40e88fe08d3b1a6404484c519ea476c9a040bb86ce1a642c492cb18724a1405d81cf098a130c5ff8043196e49146e543678b120d9c328868b18722f14888920303a2131c617908686cf1a742c4868b26be204c1b38651109e4d8c31943678f9a2124798870506ce4b129b1c7131b1a1b9c94094f8a6bf215463d534b8712205a962c84919ea3f82798c087269535a666d8b2492cf490c630898712ce49446d18bf92869259e5c98b8d1ad22dea46fcff916421cac567469f98c2245c5df8d1316551a764b3858911be010434e869e8083124c541804110251a7e85992c51e9e1a7a34ec69d11bf1a2c859936311be1f344248441191a3cc464685891506020c0be863b0a9a094438548df8d164d7c46f5363a1660d448a0843d063a1f7c9fb8d8691bf42cc42985890ca230e4319817b0e26237c76c872928714d7e2c48a830dce53bc4099171276e01061928040a6872e2c5bc876f172d4ba65bd924d25d14c06394872b15a1455e25b84d8996f455c286901500ca3e024fdd25d0e05259e2c488130faa2a0c507832512ce27ec9808cb68d3f3cc49cc469d8d3a1a7c9a15359862e4a5420182a707b54d2e42481d1202a18ec9a4c4730e0533d63ef8cf4a687497440753419f2e4e9c87594069e573cac03f5339871a2ab2999c5891a0d4c5e3018fd8a6031a7434f8018a5c71c8456552df87ee53b2959c70f27614abe5c0933916ed259e34e87db12cd452ea37914aa54703842de529187ce2714485527d8bfe451a937cf4f0ec52fc61ab8bf123d549962498e60a4731f5ca285227898e203a90dcc011cc208b4033849ca4332d846718ac6a34f2c645938733159d46963b286e7248546263ec8762a2cb2c9c7168b10a16710fc89c4f57a5e61162798c7df09821c0a70bc8530461371668b8cd09a67021403f83250f3933f66528016993f34cc41b47eb88522c52118c85d10b208c2316cb5d245e171a118c7eb00fa018411888110c5a327c67e808503b20f749a982090fd21c1267ec01705023f841ee4c9f846240bc0304231950608c23cecf5707b908c60308d630fd601f4346880f1fc21e7467e889b0462327ca3e804299fb1f641428763193e1424021479d8d1a4b4400a8040846301843f5807d0d1a3f844078d6324fa226c64f804308da12dc2398d0b0462341c3ce924300fa19cc67e84c91042494431e83df0c720adc0ba80690d5a14ca685c2d705a61c1267ec9c310de4dec545cb9516fa1c945a0489b85b20b7438247eb80fa01842a9c5530aae1c0a03ec85d00f918a65ab8b0b1b062af2259d3912551053ea5a8b5c80fb2a2c44d8323003e006c030807d0966022404388590dfa09341018209089e0f746ef8629029e1fac619d3650dd1053e63d86050976159440d84a10d7a053c023495b92b62d32545ca83113524e626291009237159470b489b80c201f492a80890dfa341c128478796a6246c5b144b3a1ee141c3eb89b724aa4aa4319407d90ba01f2060c27f0f0e1d7203ec0c1064601f403084b311364d9c042817b0fd20f6c104870491370c8c10182050e0a3dc41ea44b3896601842c780c1003e01f45f984c70c0a206c00d88591516226c85d8405067e276c329856b26ce4b8c6c684e29137490c1ef8377003e2fcc2638323003651149b380850fd224e438290a9083608d444d8d0b10463ae407b89c91a2e42849b14a8b8c0a007c00d885900c21fac9b286e90dce089c9cf84d32552069435e44b39506030603e885900c240bc5f98cfd00863cc4236847325524e6431d84b329de21643ce80610e0a0b5c9548279205e358c0608231056d030604280c0896709e40428d6305a639843ce8231056e03060608812878f2cec3d68b3881ef3a745be407d80c2216403e8a8b050e0c8c619858f1fc210ec0bd83db07be42cc3d484b301ee0f1c9fe90ba81ef01847f0841b003603dc302881b06ee226c685cd0b15fe37145794d0b9a163714732cb950e4e2b926e2c83913aa4a4c6308dc49a172df4585913115b1226e5c98b1515c62bf45bd92bf060252b207bc1cd03aa106c016889b0c12399407b8152913753fc685883913aa4a4c63088230eee2d1c5ab8af31616226c55e44b380c22a2c7f081cd0b1e007c00d84b32852181485f86e90dce189c10186bd09a61c22859c28706462a2c7f0817b07b607342c7801f17fa1c0c38290b30c4e131c10186eb0c0a34be26986bc951753ac5454c33950601f642c8061205e01f4a7a8d2f1fc24ed461980410f1a142400c87d913ed34be030902f29d24da403f4cfd82fa)) (q (ReplayFast.packedGroup 6 0xc9c537924325b920ae65b803b14be11040bd8f97161e2ea44d98c6114ae215440e92431fba18f4954882b27920c5c57b4fdd82f61a2c31a88111b8e51727cbc855088205ec34588490f523e5c588872314ae2c2a7cbc855175226cc63089871f023e5c31e92a919664f2418b8af89f2f05ec345934d064e13945fc8b769f0305ec3458def1aa20f7c31e945d102218d278ad1410aa215549c79322996f213c42a8cb69c7b08a43744d9187c23a4445f4cb7972631363988ae294af1a2c4278855064e4d8c259863a92cf0bc411d8f0d08b91a664a48354807702143458855109e00ec2c7869917162e5c5c88769134e05744b38b291ff247ec4e58b131316110ca39913905c22e0c89f8a4309ca3e5a4d3c58f0d1618d49c8939a92cf1a6442a8b910d1642cc34fd15517051a6601d858f0176213c42a808501121a2c34c9057088651cc89c87a905c244fc34f94351f2e4ff42728d8d09fa4e3c0298d911f024a049d38967169a2c9c56183e727964a8457c4967a74e1a2c2c785db22ba26cc6308c91130e259c9e586ef26ae0844a3494808d3f1a6401d868b28e60b8482b858f14de34dc1d746998076213c42a869914ae1a7c4d38bff8b1e2c448708b2725ea318448b8c4c934f1c5c5ff469f94ae163c04280890d1644e44d3841b202a32dc0ae886b00a617c41c4934b136626ec6308917191227a4626869f15322c9478a8b0e989b1a2c5938e3d16211a7e63087691bde1a7c900913294af2e4c9ce858f0d162ef44d2c72f167d1a6642a868b21664d0442a884f0d1642cc01d93a70b1e26945c08b110d32358c05d8b4d0b1e1a2c57c83f706023a8456185f114ad269638b8855109e1a2c859803b087e4ed49d387690b1e2c34626831722a2100c4d293d4989b0e1482a8af48ee3163c345805328ca176a01dc0bb109e2154a03877100763f74626846b15f531369d38c4d259633ae38b8b7e989b1a2c5938af919d63132965c7690e2e4daa7eec68b28e60b842218085011250ba01dc68b0ee251cc17082dd0886501c4278855010a0c749da8d2b14de0dd41ee942d07be0ddc07d815d02ea1064147803b01634be45c1403ba74e2e8405d8ba30aea205c48389b3137a00ec6078c6118ee4edc9ab80b1095a4b2c63094511eea20944e88a9d060a3f723b8d4070ee22e0c42a92f99722455638d8ae08ee3501c05d884f10aa1dc45ddcba117464e9c5ff9155175226cc6078c7717762a645c4916316492eee5d489b30d8e1c5c9f64771a80e21543b88ba19a5a2d723b8cbbb109e501c42a8b9f25f22e8440b89b318c21dc45738b15161e4d54588477181762154a038ba317762e7c97c8ba1102e26cc63094e726ae4b2c5d08817136631849ab857529d23dd43b8830122694be66b1925304524be2a74c2ff062e2e8440b900113661b1c6309356a9cf213c42a9407274d2eee21f868b109101ce2ba90010d921b2c7c6807317751dc640b89b318c21a2c7028771104151463458d511bde1dc631e83df0ee1501e3459406a89351445885239a40643dc22285071c32512491c54e587ce26a482688269c9b393406b54dd922e344a834d1d320d145663cb88068d3b021c2c784c50d3a13e48ac5481a9022c92933d15b24ce372a7fdc11b1ff553563978b02a7a7163c0ea81d12722014a6e6c0151b990fc67af93d307e1532e5d4830929433bd44d9522184120942848d091244141be108906ea1ef480c3ea8c8d888a32326c3c351087a417ca758d86908f480c3ea8441191a141c87b89b7108d520e37393630dd653bca6f8229205e18ca52fc01914bd516e360921586fe48527c6c885110221a4a2d81091f1951c60b383c0a8df326c6768445258a2afaa35cd370dd608a492a545d82f611041eb49e396562c541c28309102e26c45e389e30e090a9e153828aa4b700545f3942ca3ef111491b91f724b53c061f08303083e09c47808e4ea58b0c54962437386ee21243ef83731c5e0c541b7811915594b1608c92c4a0c700ec01b9063149148161879204a8b722344318109210551463918b0aa88b1cbc3988ad08e9f09cc3a7521586024002760d215146728cc7608ae0a8872cf42428b78a8731f84382515f803a457a71ec30907ce38f2a1ac089196e2f14040543185be1c128afc4b522bd4bbe6c694f899d72e245c086c7010a022405d89b313624bbca41947308860c547588ceaa85f0c54675d42d06ea165c675542d862a0db4a358374a843484c6c28bd307c61162a0ec3e317a5501e89c808501123f829fec59508e63e5a52fc01514bd22a601b88a8a7ef3f7c77a8922a7df3fe458d53eda5de2c9a738ce7115b138565a78b4b168e38545a853e9968e1cac56953d785e22b8a05dc85501754eb640282d10eb94e469c8863aa5d30a2c69552d588822122925d18116f22e0c38a8ae098731e7c1d94bc58886092418f837482ff369497440bb8d1602ec61c85f902fe02d47c3417fa75a1a2c61c80bb1eca213c2c48651178a44440bf885325aa492c90180bb10a63d945cf52d597ce005c0219087173d05fe04287dd25aa05fa9eaca2f010118a63148af2a2eb00f48ba417f810a283c0bf5127a4b2449a96ac06500c627dc3d3850925a94eb605d85890ca21a2c2fc8c390c664eb46c680870aca153435e84e1033607b40a48f86a75b4eb405d44db8aca) (ReplayFast.packedGroup 6 0x12cc2c78bbd29aa2154193858f1b320e1425f868b2406106c3ea855d0d16163c5de872f163112fe345858f177a213c4d244b38076215442783270d16480c20d84b3097e2c041f38699137a21f48f84699974a205a25fc03b109e215419384b30d16480c20d87d501760e1425f880d06122c6c4fc8a7d163a205c30689b3136226f403d8c61178e21f43428a5f17a6042c08288c503c611741788ace8abb3bd448589491c5912fe1c2868b2406106c3ea881713622f1c34c44b38faa278a193c68b141e211c6878d6500320054259403b864e21545c8803b0d3d05e60d981851e1900ee0bc87df064e21545c88087007631545708733167905e601d83271db22e2c3458855109e2e445cb8769097e269c9e9815d206a073c0bc817b00a62ca48f791fb19422c4a25fc3271716213c5cb885517221da405d8b4f00761a2c5af8575097e2ca47fc89c90aba2e0c3f386c7290d1576193884f172e2e2c42a8b910ed202ec25f8b291ff2272c4cf89c913860f9c5a78b5f0aea00ec76c81b11542298450e868b0d3a50f43d48ae105e21c9c3fd87710606240ca088e9b0d9e15723b8c32716f2111405d8b4f16be15d44278b9710aa2e445c5868b15f634dc9628f1726c6520c817847b1942345431e93448abb0e347478aa306623c042ae80cd17711a76193884f172e2e2c42a8b910ed23fe44e7887d162618b64d48ae0897f02ec1938b4f16be15d425f803b064e3b6422088550d16512a25fc327109e2e5c01d8ed910aa2e445c58f811396262c4e4868b088205ec42487a914ae2de43608bfb11de09ac17f83dc86e72acc4da8ae886cf1dcc3ba8884864f32dc01d868b10aa0c9c2c789a702ba0d9c5c48373164a12fc81a8dcd22b6499c3168dcb22ba106c4d9891710ee4f2c57b44bf964a2a6450a858f0d161a746e6916327a6073c0bc8b0f00a632848f7437390aa2e244d3858f0d1605f40bd8dcd06e633aa1b3c327196e00ec1b389a70b1e215434584bf206a373431685ed295518b63459225291d12fe4d3858f10aa1a2c34e8dcd27a6073c0bc886b00a617c48f78ca117fe0e243b48e0507ee28bc8994367864e1a2c01d858f134e05ec6e6817d0c5a1dc42a693230c7a12fc0218373196e21541b38cc7145e2be2316c68b1e290d9e3b884b906cd0dce2628f93087a1dc2193c32710aa51b45c44327864e21548d04327996e0c9c42a803b06e6140c42a80bb169a2c9c1f3922f1432297454e881d1066183c40b8e05136626c43b292430ee61dd46308c9110f231bc5e6863d110223cc5d08ba30a6a18b45dd8b810d8e3dd425692049777215450c8a5d153a02ec5a68b2712662be45518ade97470f9c05d922f1432297454e8b4d0d1647dc42487e715be2a8c57c8d3724b63c5c2ca92c500fe328411494d326892a8e1819411066203345514ba1922e2c9c58893ed25ea0c243a183ba86e70c9c65b803b17420e6c8a88373010e1f7c3978c5515a12e8601d8cb7064e0dcc3b48855102e38144d983e707ee44cc63093250e4618f4590893314a71c5c5914933810e1a2c67a8d37062a3c5c92a822921d642421b9c68b017624cc1bb837310aa20743f38bbb2596478c18a91d886e70e6c1ce8ba506e6211464649338ed238141f3882b8e622b3a193c85510560c9c9a046858ef24012193c82b10aa2e8442a90e1064e140e1cd8ade88c749546b14327905621548708b810d8e286452e8a9d017632dc1938535174615d4043803b0d1620cc3078817200226cc4d882ff181e31844c38879179a39cc92b850308c607bc82b8b110c92450438887a914a61dd44428881126623cc31684ab095a359a316c62d120e070c3424a539c0a294c1ef826b1a5539ce31e86531ffa4aa2231c85517021b1c05d8cb70a6a2e8c800830115f2205c4d98c61179a0bfc50c8a5d153a15d4043803b1066183c92b850320ae19245cf822908c635047024463902e26c443c89b3181e0bfc2ba83df07f20d344428881018e39cc47985a5095a118c8908684a0af415c5cf51518e2e2b6a89fc717161943864158fdd8e2e4712415c3270fbe1a2c424841b228214d40438855017632dc01d882b1696285452c8a9917122c3c5ad94750aea2ea44d989bd181e21f46798c551fba120c59c4fdd975226f443e911d13622f1c5e988c51fb920ae19387df010e215401d882b16ba3d2662a9444905700ec65b832710561a2c3ef914110aa15d47a4863d0ca64aa45d28ffd903a205c65a89b3018e31846a88821104a490c1fb93a915f13d2634583270fbe45045d2803b064e021c92b850303de32dc41585750fbe1a2c424841b228214d442a88330c1e205c4d989b1181e2f1c43c8c7720c63ff45888a9d14be01ec085810918aa2cec24193a1110a220443488f30d0a3d2282bc817136631846638cb5104a2be406383df038d3ff601d8cb7010e495c28180bb1056205c4d98c611aa219246078def1ffa31dc4de887d13622f1c2ba87df0d16212420d91410a6a021c306921326aa2f4c4628fdd0e462b9c5858c55145e08a47f54fdda426297c08581051b0a3e5e0f1845c94bf241c4b4835a90571f7c043885501762d3462a872f165d0c9e42a803b0d160c9c3f392d5002a006400b84b399361c5c0104327807632dc52f881d0d1611040bd885510560c7463f8d0707ba1e741ef84b30412)))) (q (q (ReplayFast.packedGroup 6 0x40ca6e889291170c0c2be816301fe03247b7888b1209394e01886771ca5356e2be86771ab51576180855ca1af18147dc50cd88520de418089a49a3719dc68d50af8d5a1382855c0eb03d6054a848c6650b75417e40b839b1db9415e2fc86651d9915fe031827f22c102a62bf80a8990b17b4642502f835a19c2812c5fd1d8937563318dd4a00b12f4250801f08e21c0c3848bbd05c23d9a7d2c8b326953afe8558b2b06122c5208bc11b022e33f401f4d0f8bb2075c4074895912a20da265c3150632132c8f78d0e9c5312f46908c0d0a962fca4dbd1671c5126d637287bb808e138a212cea7181a046c8eb422191023e94212830106160d6c11d82208daf16ac2dd448589da1eec3a4432b8b16124c2df803d0dd9064e546803b1551035e6308c0f0aee40e441085a10542064c28e888110e2016c45089351322121436b80d7065626d44db892e8daf002405286d70911121660785770b421474496848508fa1e044da80d7014a028c4978741235526d660785a10a3a3afc4da88629ffb17ec7c343e587ca50727f3cb2d1f6b385c5b84f81a28a1d6a53dca7b12a13d7e9a4871321ad376e3d48dda988f08d46234f49803e391a78ac46d1fcd3ab6756803b1b853c3e8668b149e030f6c1ea81d120553bde20d83d51d553bce5828b4316a615845a28031183e20e26e1cdc310ea2d0a755ceab236e4b6a6b4cb211ad22caa6ddcdbb162938b6716929d06b5291e5238b9a9cef2d945b7876f16d1288e5118b549ce740dc2d28b3f090a2dea70fc429161137367fc8b2c9b8721d46e14dcb896e3f9a4c1c98316c137068db8e2c904f0f9c4134cd7a84e275c68b8cd69b3717bc2ee4d9199ba20e20f2c11903ca03a40a84cd5846a33543844d8787ee27fa6b3cfaf1de60f5a6b2c8dd085237144eb4d0f83ae176a67acaff162e20fc5cd4ceb924221bc4928d17147e39dc8b64bbb8b0e177c2ed81d717752fee5fd915299c3504c2274c8da6ba2be46688b10989b0c8c8574bff8bd2161c77b8c0897f7021c0eb805120812eee8a981270b760074336849e9747180c2c692a297433ed45b84a8b96fa2a2c3948b98951721742668a8a82b304740ac4aa3845601a253bc2031c8d297e24c85ff0b82031c3758a5784220cda507c9031b120e3c5a98cb101a620341818337165a08441188b7115ca08745be88591736190475985a693c71a3c8d849b79fca1b343c049b59f360c143c089a78d9e24ba4d2c3f72985260e58391fb16392536389850c9267116422d82e92799137625b848d09b923ae0348c5f1b8111e6408847890eb15dc2ba8b54908f0e5c1838a769087342c40347718b1616344c141a781de0e9c30181a702b51b2e2bb8b708d93177408d8dcc8d7f2f2c2d2469f90a62cb234ec3f705e221d422c468b87ee10a46598ef9139e240c68b887d065e40947f8462d871e0fdc320894c8abb0e3c2148e9f0967345c77c446b8416204437e87050fb21d4c7878016888f2ca44f28afa8817210c42281da836b51548e840bb836e06d41ab40a98d9a24ba039c2f1031e3e5a029d443169d00ee429868b017600ec0398053010e02243ed85070152212442a869f088e102c23586c915f5102e01d807300a602a459487db109e2e5c34580890aba273c43e8849010e111c42a8b91083648e44db8ae12552393c4998afa80a701cc20580bb10aa00ec345862d287a0c9c25980531db211ac57d8b9f28521a72316c85500e6213c2058b9725ee01cc427840b16522e5c42a8b91162600ec184841d0faa3bd4491862c881701cc01d8a0f276101ce01d8855109e01cc054840b164e2e4c2ae89c91166140c40b469f8d16163ca2f455d9ff21d9470f440b8e2e00ec03980a90aba1a7c044808720be111c59186bf06062bd4205872316e51afe01d807301522c8c04480870fb6417c223841b10aa1afca1186c988162e7a35fd4a1102d1a7e04480870fb63d222aec84f1899102e054868b0fb6417c20592970a0e021c69b8e1f136e51ac2cb86e525524242054c5070fb61a2c5fe925529ea18eca01942a80e702ec427885500761a2c03980a9064e12cc029855d16ba2c9c5c98b4d170247dc1f3869f0d92381435f876506062be434e8b9e8d930e441ce8af9258a2b0a35fc3e71432297454e88171c0a40044d987650d7e1b243658c6119222ddc637869d0c922be4197829f1b211a7e00c944080a71a2c25983270b1e014c0928dcc8abb1a2c01d80730152157434f87170d1612cc19380bb1692326c42389b30ee231841818ff915ea1d943bb869d16e5211e40b946f28451dc60d88a9514220f9c4d989bd18c221f47fc8f5f0d0a2f343b2877717a62dcc462869d15ea508c6bc81e322091a7e345884f064e4e7234ecd370b2a165ca2986e88abb0c9c52944b38fba51ca193d203088643da054c68b141e361a039c0bb109e215401d8327096602a45938b93169a2a7452e8a1917022c4497a8309070a2ffc5ae8817136626c403d8c61122e2f1c43c8c6f1de2192403944bf8c7a43e2054c855109e0c9c30780a880a71a2c43580530bda1ac4888804881531ce49ce913f01520c2452940a9870a205c4de887d13622f1c4d9891714a60f9c20e935f1b36338403d83bb077a07e405488ea896700ec42a884f064e1a2c90187d5083612cc5938b9329962c42259c03b0d16) (q (ReplayFast.packedGroup 6 0x3b746df42c9859217bc6c042c9a96e4ce49af824d0bde214c2c3858f0b22217442c8cef0dfa1c142eb8ca108363f848f382e31ee2073493982c915862adc55d8aaf155a190434e42c9a6720b2463d444d92463c92164c41b24e607bc60093b504221d943c5844d0c7a0b244e489cf1b12240c43e921317be28d44f88af915e22bb4575911d09052f7e6b58f3b163522b675b864317be22b299cd47526722abaa3ac38f07322b2aa39c6411e750beea3d82fb15cd51be3ed87dd002951b60b683dca46f48dc2628cf0a8d70c5418d91ef229d46562769194a8d32d9c2bb8b48a8cb2b5c2bb8ad29777176c2ef8bbb03ae454c2de52cda59a2d4aa2fc9ef15dd5176062807e86e72c041b98b1a841b068484b83d7041a0a2a08fcb2d06062bfa01fc11f007d1b2e3658b52a8ab2d6433b8b669db73b6c5b24f278be612f479385572541431e1ef90c72071514e59092c925320f9c863545198c224b4412861f07be05741ec544b95ba1dbc56c544384022b3aa20c6771495344656f8acf20922b72226cda7089a1af404380f0870f04141c38cff1a22392aa1ec1051ca550d61cf935ea85f130c90050cb803e432a47ec8fd0c3950b62488068a85716645175423855a0bdaa0ec319282b0c6c03f540781d20e841a453fd81c601fa34bc79b12bd14a626985288d2b1a5434b4aa395460d1a9f6d35f1ac51a5e34b801494c7298ca09820d064b0c9403f504da09a117a3b8cae50ee249f45a0885d27ab1ccc5ca4771965a1624181832915ca1dc45cd83ed276a1d949ea86eb04224fb44e48903065e0ddc1c9881b0c062b229f6c82317354f563c18b9515ca12649e6c73316814ed637386e91d8626bc64ed0930aa21d723b8c789243a1b9c76189af2126154464e46fb86521ce45be93b50b121dc49e693d30df62e6a9e9c329276a16243b893cd06ee4f2a9e6c2870dce4e3c84990bea7970fdc3b287831f9a2e545df89cf10fa396c20d8dd12793067c9a953b59506204c7308325092601fa020c0411cc125b637e87091c8e49744b653b1803e006ca4a86e88f971f243e5801487eb0fcc199907f066e0c1c1fa8fd4a153006c67790a90aaa1fa29d4d35f1025420e0e681cb06e93e2e7c58820934324944e4911d179a2682110c3830eee275c4ea89791a2e22c46308be52106355c5e6868520f2202c185830d17a63f545db82210dc54e865618b1116ba4e7608291209dbb021c76e539b95e22bfc5738aef15da19dc320891ca7230c5c1ed538f8eba15443b04e218fae38829b5c5910b1e149e3ae87630a4e142a9afc5930b2201fa6b5c3f71ad540ce21c903282af180c1d380ed02ad0176192805c889f0f6c1ea81d1089d4d5e19193498b32204a9a2c441087e0052351c6a300293b162fd91c10b763b14072c0e500fd4d0618094d8a6470e8c7529323062a431462e81290ba634da996cc8b21dd4c8e18a83a3218a02140ea825300f14be618a903f8dd61ba429790b6890715dc81b85a109060344065903e987b165461e52f7850e505297ac7c3086220e296ec4b70916136296dcb97265a2e6296ac01504960a0c3ec82e494d7092c53552cb89864a8e2ed868f2543177c68785daa38345348e0529783961af2933c6e90dce08ac24d8068a4c703bc92dc6670b75132e4098a170995495e56487ad158108be159822ea3ef154c40744cb899647da8f8c527228a47c292ac821173520a681b8641105148e63eb87d9002948963208b5491b347bc38688d9185d481638286fd0fd147de408831924c5364e2cb859500fd23660ec8d9281071eb45c840818afa236203fc07f0106020400a51f18ea61c0a8efd2911b81476611a8f1aa3af2d4c8e8c641198d46de6818f1aa3632d3c3208b6ca3571f443e780149ecf3d9c2f1517d8cee2dba8b3c5e50bb5458e31f8880a2bb2e5c64f8b98a2b72d943938ad6a2ab0e8472c51518bf23b3270ec7a91c3943c64d8886f136624b4878514b8f9a303289fc20304a144ce2fe90909f8315dc7e0512193de307c01848d98cee23644f7510583d21af287cc92b1385401e8bd9006813b00dc01c809d1471432641b82cd1075421e58b908d160d421658b8f0f1d564324a134bdb937e12644ed84e30d662f6c2e0505f8fe6117a7aec445002924fe5ab893f16413b76044844e9db30e8c1a44c9b87462c5a5f3c6e50b8128de2dc85bb0a5e1f9248fc4910dcd0086723801988ea1c2200ac0170032005476c90850041010e00b8019002a010c76e8c9b17ce247c8ef908700763d7420d8375146e452a76cc91f10aa477a48fc9931db2417c4d8886f002a2f9c00b80191eba3b7464d891f0f5245f27dcc6490ee620824d0c68517a5247e6ae8839123e106c21489a09dd717e47dc4edd93263b6438f8edc9bbb019c1164217842e160c4974a378032005c00a8eeb146e1e740c08063080a377287bc6210a2e20824b0c9610a3e2204326829f1ad513ce2be86770c46171c23284f29efb0e4477c49a193423df41ba490d921a1c2a842c9931db2005c00c801500862f9c38b87091935264e7ae89931dd652e400b80150032217401080431dba453c38d8c9a9327214c8ef88591326005c00a801910ba00847ae8be71dba0804178838d123e43dc2149027210a20e287bc9a11efa0dd4842841b21c320e47289022912705840ef84210cf2) (ReplayFast.packedGroup 6 0x3f343c480170b2e05cc31a8d5f102602dc3578413035d005e3c692a9002e01fc2ca91110a124b4476280611136462200bc07d00763f343c580f5002e0c6411490b7074e0e8c224828300c203bc7fe428384520c644098a6b1b9216242318feb02560e940f381da81eb1e34954807d1f9a1e2c3f2816f1ffa018423588130c620a0c3eb919f0df9005e3c692a91f9a03d42c4858f00c2118c31b85070ea63d7c38287031946181410180170dd6079c69744638d1a1a24315828393260a0c8c440f58f1a4aa47e686390c6a4c1c7e587530ce61a1c00a8f11194601849cb8ffd018e1e34954930700fa00ec3c487830eca03d4791949f24ba1c0c096846322322bf2231ca3b1b2e3aac17d89d71b0e345c95a412d8ee22bfa03ec07d1c8a385a03ec03b0f0601f45ca8b99018b1cc4572407d80fa1a343448fcd02ea1e3495480151f5a142419282850ea636fc6178a6307be483c819862b0d0e118c3c487830ce639645c98afd172e2c5492c812d018a01fc923821127ae4ed2096cb6101f604b43688b510bfa3e1a7d6cee924a618e2774d35323ba2ff272cc7650a121d5c19283dd07b6106c1ef8dd69c8b3f340ba878d0b1245ec701c6390a1230f6192881280fb3f340ba803b0f121e0c3c6928b00fa217a231cfcd02ea1e343c590bb1c8a4bdc3ab84630c7630f42cb807e88c73f340ba878b21764bdc18b94131c06118c00a4e459f5a4fe269ac575059d2e8e32483f7137a21f44d98c9111664fd4446808d118625840f14a9f8aea2a7a192c3230649295e1ef8a56942712348ab43a5802a1f5c62a431b8bda278a0d3c799093619b42994159834e2e520abc60910b2008c0ab806116d6391459d8b81063625440ac8b5d1bc22f8a0acc05515f2214c0ac431b981e008c0ab806116d62d345c986410aee04c454e8a5d1432035c2d14159972a008c0ab806116d62d345c986410aee39145c08a9d14ba286465989c91a2e22c427a8b11074a056420d8423164e0c741b78e5901f62d7433b921682b3286454e8b9314ba2e540ab8b4d004601845b585771702190465989c91a2e13d458889c310de0ca47228ee710762d7433981591cd9055e30193171622055c57c831b16d6279e01d8b95153a297450c8f87018e43345fa431b82ae2be498b8b1100462e043018a9d14ba28644298b9506362d742be8677278e275c68b885909ea2e4a18dcb1108522be41bc8301153a297450c858718a2318450941a780762daa0abce45262e04be07683a70c0600b40d38d3502ae072c5d185f7025e279c18d849b1f92427c1a545f78b0e17da5d1c157074e180c69a81cb17463ba4097526181da4982949cf4f141642543ad51efa8a22752722c85315be008c5c094d7162208f41c08bf5153a297450c8b9526ba12cc74b8af8896712cc8504c1987020c0460c4be390a62e52416cd1917c508c64168e4518bd008e011886715f1008e1948853172a008c5ae91ef169a08c45b5885929ae2e4c9ae8ee68463214c1188b94a3df2fd44298b9506524c540118b5d23de2dac33b94d716224a4c46e51ef8c06214c5ca8a9d14ba28642c48f87018e4334869cd07162108c611893149833087470e402390a6008a2fbc3a70bee434c35a8d34804701542ec80230bee306270ecef907ee383a60ccb95262a043c95c4a1394262fd642c8b92942732cc866863d1da5043e00f84c3229d008e2ec802306ee0e9c087499b933632ca087cb1110a62be418086f1172a45bc08788d9897a387460645d9874a04742ec881118324d7a2ecc3a50bee39b45d688d91426176246cc5f7175a131473681d927a22fd418f832111b117668f785d9194152e60ec8fe0a94312f4677935f1e4d52568d5870aa91f10a457f4f279e4e3032a43c86f284d520e2638bf2a8d70c64a3553cda79a2b92a40cb2716ba2b0c588922f297d51ee2618702a00706a4158834508213c361ed9413051526ae16f82568b2721644d585930b0e163c42e8af916d6286452e8a9d169a2e4ca3d8ade952b005408d85e09357164c0ac885d16210566164802d02b1164e08787ef2005043e42c82c9005a056409885870b1e164c2c8935f1022043c5738af115ea2b2c57e838110ba2be4178885315da190451a8a7515ce2bfc4d5882510424cac1ef8777291e2bca4d5c4291386273c437887d11ba304441c845d031e19f43db8f0c821f0b2401681590262161c2c785c313562b345188ad314e22b5c57183011f42190442e885307ee2b7c5729039202610a44e489c3019a025c68b886f0f6a043a4d5c2c9005a05642c3858f0b2616449af881110ba52044d58b0516122c545868641071a1c9c429869d1616106c755948f18024e7c102819f07b926ae164802d02b22174a4085870b1e520c4d58b49170a284454a8a55241651d24d5c83306f60b2401681590b0e164c2c8935f10220bc44d59273290e4ed41ef948f09914dae76e8f0126d5523e6009495040a3c043825487842208746008b7a935710a4178837b07ee4ed412e89aaa907161c2c7859110a62d4c5b88b9b0c820fdc3938cb316fa27246008903298d52062c3858f16d6286452e8a9d169a2e4c588947b90a61904a3a8b9482b317dc2c38593074a0562a3ac3010d170e3434553b5860210a48c250f9a1f2187a75bc20116452f7e9af8811278a20e414387a926d6))) (q (q (ReplayFast.packedGroup 6 0xde477c8e1d046a07c44818d1711621c1472390210f5211847c688391ca20a62a03c859165615d457489f914fa28f4559838f10ba501c59389c91df2356480493f2a7cb0d7430288591656190458f803b165a4fe458e864915d227e453e8a3d27ca535c559838f10ba2c9ca0389c913ae3be480493f3026f19fc09b540795d236244818c731ad611ec10886eb1f7d4fe625e858f0d0e176a9f2c641163e00ec5968ae906ba27e453e8a3d16023aac25982350e0a1ea441c93d7a04e2b3a9e9cb2d160227e453e8a3d1d5612ca9e7c85d164d4f2676186e8a78f1514160888ca76b50741a650058be6011c69084bd09be40143569040a75b21645954a6794ce08a40c053a18d26046c64253978c964dae0688cb4a6c3205c4d98c610c924f9454f533f979a3ee444093f3201a20e26dac42d1b694c8e3db911681af303c06b9036a62f0c1c066833297932f24a0f53079f9a499a96bc67721354b4601f816b28b94b2e2fe85bb21b20382946c5f11cd9252e2bb894aa517060440949678702259a499c399126531ae7488c6a99d70d4467544b386f212ca93ec833283522b606888ac99af0d4466b4bf186022fc2872c18121c9372e00f8dcaa4f3039c4094f67a6be3d9a762c1811d891a761c6869c9b830d446e04f15803e3c5281ac1d320691f960c087e49ad70e3c6b544858d8e121216bc2d72759457e2c8915e9a6705dc6995265a6be4b5a929cd93251935c66b8832488d70c642355217862a501a8bcc5912595455601d9178a0670c74819458d862a4552190c7d50eb506062c5832081cf0c7c0c0407f81ce01fa0b8c17100fd05ae0b5807e82ef05dc03f4123824601fa06ec0dd00fd0386070807e81bf037c03f417d82fa01fa05bc0b700fd030e061807e817b02f403f40b9817201fa190c58d00fd02d605a807e83030c8403f40bf817e01fa04fc09f00fd007600e81808037006c0c041278036049a094c01b0251483e5718735167d482e2228c2ea31b2adc55d9039158d45be56b91578c822b4a88cd32507ce2c7c3208b1a9917322c81c5111897217d42f04fd39fba36c66d88b809def077435e4cc984524d7a60bc0eb0cce305a4cdcb71162e2d4c320830106f2266a5f3c677161104b659d8de116b9017637d812c80873f3402e80430cce33247a38be69cb720dc525927898a706940cd92f680871e243c18d4900861e0c93f8c5300ba0a0c3c487830eca33245538e5b22223f4c5618ef716d54446a348b6715b6357c55f90ef01a60e4c4e48d891206169c23d86eb042235aa7e9caa705061e243c1876504023f4c4b783770e362b5c7d68aad0c82272406983f71b12240c19b8d4d0b4d3f4e2b985771a0e2c7a77bc0d32659396e3c189629c8b055c5614dd9818e40da629c8530f0634e23b8c28316e21e245cd876517be26fc9e9877097bf2a9c5648b9b16a6190441083f7141e272202ec78329561e0c429878900863f346298e5b17be01723f5c7eb17352f7e6ec8bdf26b534bea478ae697bf10a4103c71b159901763c187890086214c7e68c531cb60a0c3b28e3900ba3f4c9cd8b7115ca2c5c5a9864129221a7202ec7830f12010c4298e391f9a314c72d8765050634bc103848d064a1b947f1805d10260ddc03f8bdf050e0f7c7224e5b9432297454e8b93172a055c57c8ac3162245bc88842078eca1e0c3c482830086214c7e68c531a5e39843758207040a3bdc71c8e5b1432297454e8b9502ae2be45618b11222353145a64e5b8f061e2402188531f9a1d941418c531a5e39843758207040a3bdc71c91111fc6204c1bb8bdf07be4dac6e84bdf9046270c4e7886f10fa2f7c72d4ef788364f2477b51118eca1e0c3c482831a5e38e47e9939b162e52449e54d2f9a5e52a2629c499137e17fc62983a89a5f4cfc65193291d564a6c4118d2f2416270c3d99486a1cb486c2388e60a13f077422f50078b323c427f5c32124ca01fa78bc16d26a533263c194aa97cf2a9c2ff8499008e3f0c93e412ba1ca04aa50bc0eb0c06054a021c85300851f963338ec48c4b0bc44db446b8452083a071ca171a7a01fa021cfcd0f1611ac18b90bb0c4a010c1d1834901c64c8a021c46b062e1e2c312804721760ca4141878d1f9a1e243c187651cb24fb45f38feb08363bdc63e82850fca05b402192950dca33249b08e1f1e2e3f2e33b918c9033206435e4f179fd64d7478b8fcb278d33263028cc89fd7298c7e98b9b170e2c5c5a98b7115ca2b245b18105047a28ac320835b1e7a20827e9cf170f6620e47e5c9d518c21c6c7d6cae315a643bc56b4f17970a2c345a4920b28aa2472531ca63172933860cd81e719c12f9e07786670bf62f9c94a4e59862e0a1c1148e459ba24924227446b88d61e0c2fd8bdb295511ae3c482830f061d94235896f295537265b58ad71b2f1ccc599446b86ee0e8c755933f194634bc6af846b0c8228ec5b5446ba71611aa6afd20b169134be41093b91392273c68b887d28fe1ecca678b229a332e6c5958b1516c22b8c1c38ac699472e147e98d19279d298e9d08b6a94771c6c56b49439b9228bca0a46af9e2e3c4403f4597870a2c420b9c17300fd165675293fd069111ae58d8b4d16a64b345828b490612541a231ce2f26523812141c7890f0600ec00b885e81eb16242848493200d01f62ba8943102d005e3c692a900fa) (ReplayFast.packedGroup 6 0x234e44088d30e6a0912647c7cd17d117360c88c8e82672074099944b298e173262bc77d0ee62dd2513c855144d245634786930029173639a93428267289c59a8c4b166a289c099885d103a289c25b880f298a506c94e93430b9a3f642b78607122a136496e847b1b1a4eb454f863d0c824d3473b4915903a4a7462b88168b9b207451384b70e061f345239343298a506c3e887a9101e4a74098890d102e011c73b89b110de20dc339906b1b1a4e6462b4133944e2cd409985cd23563c2c00a490d902e245484645cd944e33bc40e929d10ba4d0c2e68817136221bc4868d3318af06c4a62941b103a4a74a258a2718ae291c3e691e298af26cc6308c570a3e207c4de887d136221bc40e8d691496108c33f807b08b20ba4a61490d883611141b0890d148d173640e8a2710ba4d0c67780e70b9a5314a0d929d06de106c0ec844503a2291c8b58e771b264052099c0e7166a1734a62941b103a4a74a258a270eca04cc2b7885d26863bac1d08fef21ae32841ba809f049e1c0400a880710aa0b9c17b8a47054a0abc897817707b144be39583f716ea29445068a9116424b24a2987731df20c0c8118903230a248c1f580a91d91435e40e8a2710ba4d0c303856f0eca44bc21d90d6a25f46ac8978014a1af106c7f783f7103a512c0f481d9088a1af4523863d2656025c4e1872b18462dd4590873f03713bae40e8a2701ce21749a186070ade173494e944b0eca0dbc1b88701185e482c40394b903d210ec52382e70d7a18f4395945282672cd40738a27103a04cc8d38673144e128c2e694c52836207494e8855102e291c4d8886f10f220ec2e3841b0afa0dd473b824f0d1a0052099ca270ade3f6425180e70b9a5314a0d881d253a1d9442e93431dd6201c42a82e7102e291c4de887d02664eb42fc90d7083632841b78375075e093c03f949b05ed435e8b5845d1cee077432886bc8267205c4de887d0aea241c03e9397020619fc9b094c30856117422c8133103e32d2775c5cd103a4a7451387a90f9a1c0452383750836310a2e6d4c52836207494e8a271dd6128c25d84b7234e03ec40b8907136221e42e68673144e15bc40e85750afa4eb473b85f90ca21af40e58cfd01663e1a775d4c5103a4a7451394d90232011c38187a90f9a207452380fb2836289c86b8eeb20d64d0c9d6841508f62a7c729863d261e39daa6cca2729ab46ac38154c5944e12f467794d5024a5312a6ac4bd19de4d7c2f685dea9a715bc40354d18f52394a06bc64101ad533e39e861ca9974d0ca63c85d144d53168d5947b0245269e18589a6a3ef176c08d91f6822f130c2628116a98752fc5ba877f17a952fe3ba876f29c121fe340887ea8372d6c3b78b56a75b2d2c3b78b46966b2ce43b78b34a53b490c9d6929d15c54f3e9a1885d24854eb6a259243253b0e6c8d3c85d26853fbea688af29fb32b043b78abc9f7f3efc0e7801a9f7f4c4c0e7801c9f232c148778b089a9b179426285da92733b3c1b647258442331c59446db86fe0c0421b469f88523df2045c67d0115146e1fb903888c31b6c7f742219fb2216459584610a3621747c888211392240c1108b0112722a9c5598b1b0c0a31745748fbf1ad5146e42c8b2b127208845808aa715663f6458d84610c0a25bc62e837715d24ca499580d31392404c6c48903101a169c1aecd4d1ad506d614186af036a1ba2110c69f06a211841ae8859165608844298b2d1d56146c49c84bd181a3c9c38487a926be4ee43b293b08a372174593835d164240143928b188443214c7ec8b1b0d3e2acc58e929d06a2488c42e885916560e0c593846113f229f451e8b2d1d56146c1108cdd16411a7e34f886715d11a7e9d6869f159d3f6642e93cf1fb22acca0d8ae9071e118442c8b2b19664ca44e48903234e521e24c8a5f29de4532a0ac6731aa94f3e5678b210e4e4f3a7ecc6031fb22c04567941b15d24eb434fc46113f229f451e94750d3d04be74b812e8fcb1ba4933822b04521f929ebcacf282a2c9a762c42703be1172609c3a3062a0934609446188c22c6c2fd93d718ba3b12609c36d182607560ea81289d8b118458d85fb27ae2b3c42e8b270c7a21647628727163a2c842c39455a1b249e2762c46116364f5c595932906ba21745748b2713f229f451e87271642214c5969455264636d47628b1f1eca469a762c63d0c8e191484687a90f6a1c145db824d17a60a3c762545588c22c6ca2a8ab3071e2174593863d13ae240c52f873316315156a6b93d788c22c6c31e89f914fa28f4580885910a62cac5968eab28aa2ba486680c71ffa3de458f8b1d27ae27baa34c5fb17b64012a2ac4611636506e2fd8acf10ba2c9c49c8bdb282b1c9c5905407945e01fa9f2c60301314f4e101822c99ab163c79344618b360d74230885d164e24e474b860510b231744298b2b160228ac7558b2d0c822c7c9fc8b1d24464a7428d89d71a2e22c466a8e2c8a372c041ae89f914fa28f46da9323284e146c5db87a91c4e26826e2d41d102524e642e91a690d726845db446195d20d744fc8a7d147a4f942308b1d0bde214c42c91790b262cb45958641163e1a1c435893901f64f4c5808eab06f2371477c53d386ba048c0928cfd234d11869f28b190aea170c574835d13f229f451e8859165619043258649163e00ec596940729ae2c04755907527a6)) (q (ReplayFast.packedGroup 6 0x47cc95e9152a3e7214c97051c9a1320e8c57c51a3a57a2f8a8a9c853170d4406a528b848b2317bc2c891010bbe1a4ca49510f818e43ee1ef8c789f471f1c3ae4f5b87fa3d6c7d150e1902216e2869c38d05d210ac3df90e0a173084c10c838d07622a7450c8a5d217219143238ec9110213bc47282731dca27544ee898710fa1d44806842d21f53b96045888d201a3b9285cca9d1432297410c838d076232cc4e189cf10de24ac43e808b1c6609947d34e33a32a188430e81650cf638ca2d8c32910a62e5442c8b930b622dac4f393148b63183c5c48b770d8239142fd838f10a62e540998cdb1392270c4bc890310de3dbc04590b908f6434c2de80c713ca16c411050d3925621bc36085732822434a85cd0b90dc5434e5ca8a9d143229742b985871f3e2d7433b89ef211a43243de8bb70c4613bc43245b1a1a616c468350d39c8a0e3c06383f710a62e5450c8a9d14ba207419481571e0a0c746b3841b1df2240c19b82110bf62dac86985b9216a06045ae802f0cee06a46eb92f70eca1bb409950d38b66341a85cc21d15bd279e70b85890bf6279c869509990a608841008b949f4b17a47d285e90b0e177484c84930d5242ce2dd80b7102542662c385e923e617727d2c5871f4a16f450d809901653e96249858722a50cae195822b18ea16f41a4834f89265072195c34b06560d3a76cc0d9000e42e2753c83313de19dc75589a326f5388618b845388a6385a647c89b221e201a63cc3151db10cae195941c8cdf36b4206866f1b5a317c1158c79069a5074642c4930dd931e66d6822b0cde317c2db86ec989f0c5c5338812988b12f43849231229d2fa675385f523ed139e5658c7915f608ec38f8af4847731e457d8aaf15ce52445658a7513e228d47d292e326862bf49a589b3136226f46078c61125a21bc43e934d15de2fa457f8d2f21ba468c46e808b182201ec1768673188a03ec1ab835b101a0c3411d8887176e22e45e9886502ca19142738620988b29d44f88a35190a2bac2418c4515d92fa65738acb29222abc63c8afb1f4a4b8c9a18afd26964d3457789b318c22fa45749329048e40e407d8c4f15d92fa65578c7915f63e949a18afd15ce2b2ca4892e326964d345778691137a21f44d98c0f17d203ec6474be9955e42cc5739491159629d44f88a35255a21245f4841b002a0bb426291c90bc2178c128858703de17b4576848315d5323e57d8afd269a2bbc34890b3137a21f44d9898714ea27c451a8e2115ee4e641ab835b00f60bb440582350476472400a81b1191e2fa48ca91352131388685987d524062fa420d801506b608d4710539988362bec9cc92ad8f9a4ab29ccc69110914d364d88879020a00c457f885525594d0e63c8afb10b64cf657c930f8e622b2a971cc7915f6244c4de934a9f4b31e457d8aaf15ce524457892e31f4a244c4de8cec9f4b2b9c557810515f600ec57f8fa50f5234bc74f835b101a08d49a589b110f23892971caf115de31e457d8acb00762bfc7d287a90e6a303457552ad8e622be290dce17044131e61d492ad15ce524490d8aaf25c631e457652e395ce04142cd857510a62bfc697912115e2385c11082471222345c47d89d70b96376c41c52ad87524ab44b78aeaa55b4b8c57a521b9fc62bba7d2c8331a5e20e47d289d6a4172be43998aea94870fdc4d68def0e2e272c4c589c30ed21b1c38d8a4313da29c45188ad728ca2b8427684ef2416214c572520b90de4c8c460808b060e0c145dc51a7903a3abc659916f234e190438d8b6aa34f1c6c5a65153817a204a897c70f292d44b68a99493093e16f202ac05521ad0d7e896835f159944b621492bd27721da44d68b7ea1af164c63d4eeba2f24ae22c9c59302ae17bc42988591036535c1bb94ab254645e42628eeb225a435c31e86a9229a177407d811b2306005494282270eca29ac9b382ff234e44bc013822124162b945388a3115c650cc566520b9d56088434e8e4f173633ac58a50d790b2214c2f7881b22f2164c95184c506ee535c6ca90d7018e03ac07086932382005494282270eca29ac9b382ff225e469e5758733159544be75582211b0e2e6c5718b1519d6393a896c5ef295645e42c9921b266a3002876c1a907b1435e2f785dd0286206271cc7eb1c71423e3238884a02b0f7c1f683d504413fbe06188129fb30b8c956462595aa18945ae4fc9a4ba1baa775ccab01e13abe5c28b81103a2dfc6af8d509cef25b472a8089010a092c913947d101d395672a896c890719042414df79c2e2bb48778af09b77088498a933d040252c26b4c31d1a0e41ec0c090bf050e43ac9e08015241a3282099c81d299604cc8c049e1a0ba278262bc68f22592cd63498eae948f10b4a784a2787423f22351d0ed10491a8635086a291a7191c6fb4133903a532c40e8133144e291a099c81d026636ec1c2950111a601ec5d448d3826620746dd908f11a52786179845c91a704cca808c571822234c035806d2985234e0999501103a36ec1c28ba911a626f443e90fc91a7315c4f08bd3118a20740998dbb11ba19cca808839070a2ea44d889bd178e21f446980710f7e0b2c1608b751c76117407d81e3020a506c64287291669234e40e81331b762ea44d88bc711ba19cca808c11070a1bc44f08c57298636d433e81c3086e506c73b8e3b0616163c4698bbd1669) (ReplayFast.packedGroup 6 0x2f7c76a8ae51a72266c62289a9181a12f49d0821126be088481587091866377a365cb9b15fe2b241fb8a0e8cf3047c5b88b5315fe36242668a8b0b264164564411f96a617bc57f890300c2385c9fc8221023e2d041f68a8b0b2623c219ecb9515ca3394572833d27aa2d0219ec33d098f17fc5ed433d95ca2e5419e871b170d0cf65a98e97008e2b2419e86cb1c52040c4e488b1171e0a2458b8b71172a2d8c08285cb0c0a21642518b9b09be190486a433d9d2e2b2408189c91a2e385c66a8b6312de0ddc1d184c71d562f9458b41039afe21645c78b951736040c9aa8afe82072e5419e8b530bf62f6c9e640ff820603fc5dc433d867a2a62263c2210612326c08f433d971e2e543b4881d0b3619e213bc00b04ee214c5c78b39103a1da42638b53067a19e65fa9254867b272445888530016131c19e8ead0f5209dc8a98b8f0f621ebc59c8be317422bfc5b187030946219c8f944c78016454c3d48277067a214c5c787b10f5e2ce45f18ba115fe131c1848c1f101a2d8c2fd881b074e2b2457282f106ee2aa45128a690e06128c33c89c91162334a33cc1050ed2354441186470c8a0fe44f38bd311622edc33c85ce898f002c42987a904ee454c19e8b8f0f621ebc59c8be317422bfc2fd881b074e2b245728b6306a2304c49289a9183e15f43818705094608d42638fdb1221307e110831710a6114c5b84c1390a617ec40d83a715922b9468b8949098d2e864298b630ed22aa45128a6926aa0fdc1808379139227fc68b80c720422edc5f08ffd17421b34367870510ca08d47634be1944a29a47568b5317c223ba5f1c85300162c5c59c8b8f22a609dc3d48be315fe317430293cc97eb4c443208fb497c7214c9aa83f713922f8c2668d7f1daa29ec5078ac897c7214c9e64b398016214c54cc859173524c6498848894f71fc438249e7924a272476290db10451fce53d8f2c8fe317fc8a384990302080c37545b1862a304c94544c796c6522458b433d90a6454c3d48c0d04ee002c9e6427780162f8a07bc887232a22e40b286208017002c5fa80b384ee256c0058e45106602cc75c80d3153a286452e94a307ee2c9c70b8c8b23ed02ce13b895b1066002c5c48157257a1ea405980f70e0a08d49ae833d1c2e47dc53185770c823f8c6068d7321960cfc89f935f11360b7c66e83d91076337c3398d9a867b3914588838310664d7411091650612477c1f38d171ce903de0058e4501662c4419e8b5d020a09dc4ad883301ee207492184171c2e47dc0188deb21dd105e5c486c102ae520219ec00b02ae4af48028c7a816702cc62e860518f502ce1d18277103a002c0ab92bd0f521c0c97c822b09463f8c5ae80b308da46943739281218631e41ef84171046385c4e491f7116237c2059c00b04ee20741d18fe3245e2d7462e86050d621aac95e87a90e06128c752936312b6131c2d88c71016643ec19e45b184ee256c419841b246a385c8fb864119ba27ba19ec0fb2626172c31b895123ee0a8e630903884ef002c95e88330f5209dc75c82a316ba51ec2c38dc48547002c41982771d7217ec62e935d16224af440d83771c8a1ea408282a323ee15f433b89ef13ae345c458835b12d2173a151c8330bf6206c13b8eb91ffa0cf42298ffd2466527a13bc5fb00164af440d909913ce47dc1d88e45071e0fdc1948b890f7a1efc0ab8a9d143229743d483a90b621c0c38284a3049a39847d2846d16ba027c2be86771be225444588c61125a3be48c98bbe8017002c3d68859171a2a6450a8a59257a20cc3d488670e0a535c75c8235161e4db4259400b8f5a2b74151800b18ba181413b43c79b6a307c6ab400b8f5a20cc92b83990016256c42c8b8d1532285452c87b50f6e2c3c9b683c71a2e1fc4491892118c221bc5e6868526ea1fcc7098bd48fe719f40808b691c96486a3f8d2bd0f5a2c3c3db87b514b2285454c8859171a20cc92b800b12b64db41e38d1721ba36241cc82f10f523b144d48fa7223a08845ea8e170ef219248fb891d090619dc59c8c0d16b50f1e1cc82f1124a26847628bb68547002c4ad87ad1066495c42c8b8d0f6a1edc75c82a30c822da470b822128120c0c069838f1962279464889230fe50a8e4198eb90016256c41992570f5a216465e8b8c80171eb456e87b50f6e1eb452c8a9910b22e344199257257a17ec40d837705463ae40059389139e21f482f888711720fdc4e489031ede270c49587a905e21c9c34e8f2507523e9c74e92c1106a0594382831d08a609348fb8fa50c3e15f45ad42a38f5a2b7441982a30e4e03da151c7ad0bf62b745ed82778e660f1a005c7ad0bf6206c1bb859b1066495c42c8b8d0f6a1edc00583a3161e4db456e82f104ee248c4908c6110de0a8c7108e130fe138860c183fb104649443b292668fe32a6450a91a31dbd0a8e3bc864510462da47108da284ef447422c8fa71d8a2f546d18645062e114c5b4400b8c7a1eb42fd881b06ee20cc92b8859171a2a6450a8a590f6a1edc75c83f70fe227244e7890310fa3dbc3f98fcf23ee191482f864717aa361403b8bb7223a23b42118add22e6086400582770545417e21681df23d53f3ea4f8fcf1ff91fce3f987790ef6417c7d381df17a91fc63d68859171a1fc45df52ad894637c2918c1230bbd47de5b587ad16d147ce6698ac8a347022c5ea5153a346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fea4dac6770c8235445ad49839f96387a40cd35d14c5082e03c810310b21564144937b13ae22c44ea8c6104160a8c8b7863d13ba21f44ec899f008e18140058a2b05e21da46f7871b1f221fec1ef91191abe10a42ad896f08ba13840ee84bb10321a94a5c81d3010a0f64910920485472da43208b4a84172084955842914c635445a58ac1207a2d6a03cc859051201e44b985591456011c081860505463aac4c182290dd229ac3b28017074a021c4da87090e06082c85785e1046a1ea407d8cd716222c545668f0f239e3e424dac2290dd2005c25e942a9307216414482a31d5608842ac80470c0a2fd403c896f12e628ac0818bd7229e12dc25e84bb228a304c60f834d136a08ac0ae806902d600543ec889b0e0a1d7411a876513062f9c5b78b150612346a5f3ca2b23be2f9c8534c1f86864ff47e686e8936b011c5fa89731369304e6e1810307be0cfc81786eb0dd214a43b28fcd034a20643398dd71a3126d61a6822b1d8601a44da86b30d7606ba151c559008e18145fa828900f2040c70b8d630ae642ec72c914f27da128c25b80b901860a8a5fac56b092e138a151c97321764d643d8941307ae01a4128841b19c21c140d787a90eaa18f4373847b1072275c4588d8905464824305ce0b16850a8e9048b43156e2c1408285ce80f3010c37486e7045608a4151849700d2123476e8079217605c463e40798ab2216402186e90dce08ac11482a3008e01e43ae85550a96181427042a380c2424c9a3407984420184081826b1a06452403c8a2b19460f9c305947f169a2dac151890a8c170f9c3058adb22de1ecc87f460b85e2430495890848ab33a5c42c811f17ea182c2b285530e2612ec3eb85588c172fd455388591826047c0ab860b0e0a397c0818c1f044249cc83a8eab04020f9c56593f715cd307e70b9357212640b4128460b97ea2a9c42c811f1826082c25b8f2906ee055c30587a90fb200540f48c331c2e307c61e4c33820608849398a3b87ce28ea60fc5990172398408984d702a5082e8a787090e06203c10593b128524d22609c11f181a12f49d087d723c92fd642c811f17cb010c0308be38dd21b9c4d78497091a2a2a5f0d21d0f1226bc3738c9d0ec12f7e90e87891d861b9c8498497091a02246808a8a97af364c4094ba18b0e3c9a4b9c31512e6507259ccc8f0eb92a66113806894e7162c2dd85b901d61e448cc432b81da0caa507c3ed2025266e81c910f206d255e2c385e92082177c0eb912c8207040c489c85d1729017657f8b7d00ba206a3b8c49318791bee683831d1a7a06041438a8b271e29ca081c10327990dee0e8801a81c70c5c071828717ae4bda081c103170e2b9442e871b1729040e081885d1afd040e572885d172a0bc4081860510b22e6c40d837706f62bfc62e8bdb162e1bec3b2878b136e088485d83171cb21ec43aa889b201d1bee5a98b171d2e2b2437386e908f608a48a784a3097a2d8c75681050b9625444ab8c0f1226168467186411fcd0dee42e810310b22e6c1fb837b154e1dc456486e707661ba4507847b16a608444e48d6b207224145b88c2719aa31cc5b1437b8c0a21645cd83f710360ddc572885d172a0bc458b837b0602088475589b71d3246121bdc85d0206181442c8b9b15ca2c5c1bd83291afe1b4c40d86fb07522d4c70b8b711336190410892df0dd21bac06393cb1f9a12348a781eb187a135c05f815295171d743b085510a1529ce71186ca9477108c6ae820113ba412c56549e787ee246e32088d98cee327a416c7090412453a3d8c3d51e0250c422746cb87aa10ec21c80148cf3022404286a4867b20cc1a88af515de2bc46978acb105a27ba08fc6790b360cf436586790b360cf40818277154e047c955891b1611047e08181570cf2166c19e8277154e182c3d78e971036047c46c87690f62246e70b910904411ec63b487b127351ebe0308a3b16cd1b2e5b78e171d2e49ca33cc10302ae09dc553860b0cf21fac5a88bdb093220e457e89dd15c638e443e83b3228e29ec375891b1e4a1b2a33cc10304ee2a9c305867917b61ebc46ccb0f26da2bdc8988adc8f5f26fc7b2860b17b6055c13b8aa70f5e2b345848ae70e364d5458689c3023e21bc84347af8ed2040c13b87af0f6310a461a93548f5f12645ed810304ee49fc88483b3228e29ec375891b0d9708849b288111ee229ca33cc15704ee2a9c5828b4b0ed210a48848839044227546308bbf1d2e37da19ec59b0206055c19e8e970cf21da43208d51138621bc83986cb154e0d7c0ab46cb820609dc3078aa70c16206c08f939b210e2b545448a05149251d233cce9702060cf42cd857704ee183c55384cd1e3a28845328aa515fa0c043f583791072386c4eb89d513ba08d44818d171d3623bc630892d1eea21f414c8e8f19a21b3c75788d9240a2d8415c90210212080443191631c650cf613b8aa7171a19049b6809707ee3a5c57b411f897a38a45f981450aa64442081c8590cf22d04365811f16c60cf457f8b9b0206273c43e89c91a2e240c5c78b9507ee283c5648ae505e20e3476a8aa708be33d41809021031a2f84a3046cb867a2bfc08189c9120619e45a08b9b07ee2b946bf838d290d19e69ea8ae4823f2e5408f93cd0b0e481c6bf411f971e2e545cd8769067a2bfc08189cf10fa272408f8b710cf22d043658e6516fa) (q (ReplayFast.packedGroup 6 0x351419a8be317cf26d449747dd98c2215440e8913007624245c8877716f20ca41d891f90eca245c0dc887704d605743ae87610fb61f74849801517d60e3c92c8f8315892f9631e8f79236127ae4e38c6107da2424412864713d60d9a067cc611212166c3ba83ed19b6209431e851f138e324418183b718160cc41f58edf018e0d9c73585bb119e17f44f58005145a033c11149eb8a3e271c48b83ed060627ac5e0892e93d71b3c3ba89ea97c700ec4898be318c20fb441289090a3e271c48b8c9106060e4466683b707d60a7c76f88850afa29245e04be396da15f45af4bb994c228745dc49eb922e39ac3a189ea978318542c181f325b127ae54783c0842f32441f683030722333485182169227214c48949b5853e47541c949138f0e105c6308b7d12121ddc48948f191e2105c63083ed10a62dc481c8b5291e3105c4da47878f0e00ec20b89eb19220fb418185fb16a618244784a8b8aa652e23c3c41713d6214c6078b710bf617bc3048b530c821e1a4f5cc9118c2206c1bb89091d32302a41ec07102cd184e6308cb3122e108c43b818b177e147c181892f0c2a193220bc85d18c232cc48b842310ee062c5df851f03720c0c77889c719220fb420b802701462224442888111a223b444f885113d620f45e086131b160e3c06c91250b3a059c0388d25125d184e0f98613044520f65a68cb11c89184e659818b08460ca41d8931526aa393c4f9892100e21edc43781670c2620f24f5cc61177e32cc28f8917084621dc0c583031de2271c1f68c910372105c0138885113e222446888810146031c31e859b1b2a03641c78c0b03e60fa411183930eee29749c68b5c882f0cc419a838d071e00a40f98e4511122f0420b49c7992231845df876514e2271c1c689eb1521298e64889eb9cce302a1c9c6d91cb9033e1c983ed0606302c1088f391ede27ac0678ecb148a294439a8c871481290e9af8ea894770e840794a238e622e524f3c71f15c926d601d810292e341ec00a495395fe24060818ae5072a2e62454c103173121ee6c992531d1618e2435c6e729de1e8a318c0ef18bd105e4688222851304741ba8ca1049e0a2400a4415a6764c9c1b7435d8ca205ec3468cae851317c49af8b348433007c54540f7856206a4034400b80c2040c07b8e97051240140058b77172620649ae8b111c2e088420b87af0612242c68b8ef513ae4c7a005c0f700c23a5c8028047051225cc302810304321ea4005870506ba385c5eb8449102604ac125919f074a1054318862b09c61aec0ed435d820608643da87b700161ea407b80611d2e4014144835d158e1fac58a8b61273a2dba1aed3851b8652d443589d713aa22c4630835d0eee43bc8ad486b8e0a28ac6da886b0cee21ec3bb937890d7293470f8b091446389c5048a8d10d521ee33b86411d4e28fc7c5825109ca0a148c4453b885227ba10cc0f700c23a5c80282890206082c10c86270a764e12313c837130620e229dc9d713aa22c4630835d0eee1c9c7d6435d9db62af4585903d16ad0866081820b1456385c1108eab284e27544ee8c6110fa513c1f38f5684172b1c3f58b1516c220e408289d71ca6345c5b78ce3243503de03080f7255d06d638a8b8081ef018407b8adb0e4e2dca07bd2b300c3156403c81b51a3e0ea403094a117c9018642c81b500f215640238103001638a4030927f1a924ce407b8adf15864c545a68b6b17122e0486980d30aee19041fb91a70d8e404c4e48307120642e46b540f78416086407b8a43169108665218b668417290c5bf40f78c8235444e7887d138624ac43789cb133e272448187690aee0fdc521928315b62afc5088a5505e21a747928d6b22ee417c7d387fb0856086429d80f6836b156403c9339008e216408181b50016082c70b862706ba2be45768aef15e244d457b90730fe72404877462796de2e4c5b08b8d20e6275c6c488b125ce37c423d84a320c90d761ae8627169a279c5b5462787ee189c5a58b450ed226d4839462787ee189c4e489c310de25c48468aba8c4f0fdc9aa903916d10d766e18b4316aa2ae41fb90391392240c1ae8a628417040c005822124e628ec98a41b5841601e42ac88590fe6018470b8283036a104c37486e7213a364c4d782271d86125c3ae80690c62189c3ec81af03ce0e923f9c07910b2040c3f9822124e64a6c938820115e2190496b47f390b2082c1a8855900f2040c683831d0b322f8c730876500863f3423d848d02e2027c05f9033074a06c421d83dd07ae1d541ef81a50e06076c25186731b864ce4454887b15fa2bbc57886410fe521ee6e189b5106e432443d48a996a22d0c4a9882290f721ec41189c91162298c5368ab91586173c3da88a894c736240698971244a169a43dcb61158e21ec63949b593ae27546308823231a2d444b88b60841701e42ac83a912dd01e62ac804710b2040c1448a2b00f2002c10580611c2e38a41108eab1aba275c4ea89dd1a2e318443e87af136a486458a49b587ce37bc22c82f115b91ebe5618b1119c62d72105c10300f2002c42c82890ab2011c1058e2912c626d43d78b6a936b35242bb864106be4d746c8420b820601e40058859051215641058b6f162a2d84a1e8ac6841715641448819020601e400584cd0416182c4c1883913aa2764630899f136a2b5c5aa8a0916d219fc3b482f11ee6) (ReplayFast.packedGroup 6 0x444548439394ea085c5528f1b046a0e4c1fb88e3124e0e349414393843a024c047838d04d10df6037806d00d6013c025804d135e0df4a70823305661c9c7d18a9c86fb26bc1088217154a29d4049808f01220fdc1c68297153a1cc422f8aa1124a248c4708903122609a4549832f14fa08d453c82ff0e0a1bf438486cb195a3eca14bc7831f45085e10b8a910f120a5c34b83351b56100219ad21d066a1a5c3c486e71d862f7c291927b1b5a4faa19acf990cbd0a5e10b8a910f121b9c90e8a7517c226bc3078e190eba1d840c987c70fb2148c1f4801514fa19543468d71078a37f210bc2170e4e2a7210bc857037b1cac55041b990b22a920a8d47d280104d6526908d149103d613f83da819f142483092bb2551032606486470c8a2222064c82510420fec3be8888815f01a48a68c80814f1e7c3cb930c800b244c10b8005173232441f6830312020cc40538ae5042639fca1d8a69005202bc4e38c611212209428f819510e242944b289eb019e193436688be800b03d463083ed104a32441948e2f0192001207acc61122624241f688250a3e029c14f8029015e271c48b830314c2108c0dc887703e6062c44488711102263c4b280f5125e39e430940f5853e1b643a18780819f029c0148c6112120fb4412851f053e271c440830313d624bc73c8ede800b0fac18189c7014e00a463083ed104a242428f89b5125e15cc14f888911da245c64883310b3a3b7c09a8615000a291406792fe8193029c6308909053e0fb4412851f005202bc4e3891719220c0ca1d8423072a21dc19883eb214a03d42ce80c8826b029c6308909053e0fb4412851f0052271c210908e81b305440aa86070059032630a8ede814f324418183ed066a009c6c580af138e245c6308909104a147c0ca80c90da6029c06c8871214a22e44508135072e24bc3a183bb078206f4051839302cd04d648983ed1922362c1c68ae081eb31844848917060624bc2118743037103666488ccd0606245c6308ef1042e244c2118b98814f0324648830307da0cd46308825032a24246c58913138e245c1d885730b3a029c09a828f0eea0a5c77883c1037a18540b388b7113e03641cb837d17162d3c5b68b1301ea1aba09ac0a70b3a065428f802710e222847a940c999220c0c1f6833518c220940ca80271b1603242ce80a71ea631841f688251212147c10b89c7122e0c0c44e88a110a221c47ce82971de22df41e084330c2a059a064cc9106060fb419a8c61104a0654484851f004e362c48989c7125e04d41cb80c914c22de47f29404826b0c0c630890902661ce464883ed066a362c4898329026a38bc5bc4393a072036209acc6107da20940ca89090a3e009c4e3891706063e747cd8871111222e445088ed1db24bfc320883c815f085c48989c7122e324463083ed060624244128def20121d9428f8777015e166c218860f0c8e0e4c6c58335004e031c5e98871111222844768ed9072e04d45308b9916f20ecc5f28b3d16be15f46ac8eef22410e4e218891718c20fb448982170fde37bc80488251212147c4e38647005222244768beb0c2a23441818329076224bc1c9873124ed10c6057859b18c20fb441289090a3e40244e38c91086227cc01487dd072a4c2a3eec43113e63184484877707da20948048def122e298a218cc61122624243b2877707da2094057859b0a3e40244e38c91060628745bc86e90422343419a40af98c2271c4898bc1143a085c3f78b4f07e2239442889d117321f741f688251212245c648830307d202bc19a859d019a20f4497843107792f063ee8c61042e1fbc484877720120fb46f78825122e27cc5e08b5307d2298e057818b25b22fac0f9903111d102be0148c6112121ddc1f688250a3e40246f789c7122e0c0c4388889136a22e446888ed125e088c5f580af14c52f064f9802918c224243bb83ed104a147c8048def138e245c648830313a20fc4444885111ca23445f5883d06620e54111800714c707cc982483d98c227441f688251212245c181859d019a24bc0b381bd107927ce1f68c91065238bc6c54431886210cc6929470907b06e443b883d1a491f7663083ed1226085c3f788251212147c8048def138e245c64883030c1e40e432391b116a6280452288711112221445088ed07d210846c58335072e3b62210cc6107da209432389090a3e271c48b830317822f9a10bc9c7122e324463083ed060600ec42a8909104a147c3ee8391076e302c19883eb053e21c444488b911a223b410b89911bde2fac051842102ce1854531892e884301c421089f3037126465b590391699085e648830318c221543ee8391076e0fb441283eb138e242428f8c0b053e016c4c888850b363b7c5f18a5d13d6085c3c04be398c20fb44128c910fba0e441f589c706060edc484851f18160a7c44488ed122e37bc5f18beb87da0c0c1de92d9058a27ca5f1cc61121232443ee839118160a7c1f6882507d60c0c1db851f138e166c76f8615125e0fb46488c610fba0e444848c0b053e20941f58303076e147c4e3888911a2298e39883928fbb1f74531841b17c5298e6308855122624245c8877716f21d945314be392261f7420e8b1318c20fb442a882500762db432389090a3e271c50e8b9120122224476887111424d5481c91b10c7a245c648830306ee0e341c78ac51db2))) (q (q (ReplayFast.packedGroup 6 0x1cc452e40798b86291401a8a6120c623ec4dd8817084200d642e8a5d006a054452840358726295404e8a4104d2214c534807910de00d47b28a7b0f5204d2134c03500f221e48318a4480f309a451c809d148200d4429860510b229a45328079146a217452e8a3100162f6c3938a5080f3012c2148a491242270c01c803713be220c6b28cb3177e0de403c89110cee064487e851f11f6418c76f426993860274520826910a6181442c8c5d14ca28d442e8061177e29743bb8a5084d3027452085ff18ba28d404e8a41137e0ddc51888ff1386217442c8a5d14ca1c9c1fb8cb314a218f452f4035806a294442e8a5d02a31c9c51840358726295401a94a114820276518885d0e66297201ac39702a2293451c8fe306ee00d451a809d121631846488cb30a3620fc31e8ed3148900d601a885314d100d67f18a310726295442e8a5d05e20e9c1bb8039006a00dc214835b121e345c47189d704d220e439982110f522904a348d7282a328e47f183770726295401c8037007629a40a884c728d6114c66b41518726295442c8a651fc60ddc51a809d1216244c1108453064a0c8c0a844c78f5251ec2c78942872b1a3c9464393872a0e4a210ca6107d70e6c518439790b229921caca3110ba1c6c52e439394c21c7c518437d897a303438484d90dd6080c2a5935f25410d4e18593be86971b9c5cf4343850e09fc0bb816d09fe01a20dcc085010e1b2c227413fa28a27da04dd17d16c102567bd88208127189c70b942681231bac2368c00811f192471a407986f22fc2037d35f097a2fa2036d3b126bd01ae33785bf0936124c00793b4809f05c4034404b809629c2026c0e709164382025c06b00da0134037804b009e01e46b7808f0e3e2a82047c85d153a01ac036804d00de012c02780790e3635ba03cc06f00da01ac027804b009a01e45ea808f05fe02440498a75012a2a8404d8857154a0fdc1cb9283027e24941088e0e813702545508a9d037201e40498a75009a01bc027806d009601ac5ea8769072d02561ca809314ea024404d809507d61ba4552876507ee0d2a04ac09314ea024404782ff0422216c55283f719264a0a049c09306a60e4a049c093154a21641be4093809a01bc027806d009601ac03c8bd5012602541be885d153a09dc3b483430ff50f0624585b886fb2a841a9c08f0e6a25cc5404343811e0c5c53e831514f229b4a0e899d1a2e338c544821789861642048c08f071a29d418a838114f1023e04780911542026e026804f00d601b4037804b06f90246026804f00d601b4037804b011e538439383c0811f023c540821706a6023c39a8a80811f026c048834310ba1c2438187a923561f4410187cd155244fc2108a89046a2a84108808f0cee2f5c546408f8126023c41b89d711c20e6c1344421824a3d9a1a1c39515421c243f883c48137026c54e8343078a1cc455043c590a601821a1c09b153a12f4544809100f2024c04a8499076653bc3b29171078a2a8413b89bf14f617fc79183770b8216240c087fb06862a34102899d133229d4481886f14be4234554884b108a405455243c581360e563988a9c8137026c1a9c85d1541064e53d87fd0765026e1a983b30f3e126425e8a89096e128c04883951552064c04d857d040639849fe81810b7e0e6c0d0890701f651721cac5f9228e16240c08a8d0452080c53a8705072a1ea44864353950a12f4544857501224e4c25b84a30422024c047835314ea08ac114806927fa0e6c40b89b91362238c437887904d2172c11a80fb097a2a2425b870501361ea48d58aa902d64234a2e8d9315190d4e25e8a890aea128c04882110126023c1ca8e63137226c4471886f10f209a42e5823501f61c1404d87a9155220e420d835306ea29e2048c3c515421cac54883c51542024453a839508422a9486f86e888634e848d58c0c88430f1455083eb8e622a74026806f009e01b4025806b0f260df21e2c1b900f2024453a804d00de013c036804b00d62f5409f839787ee0e341a5d04f250504fe037806d00d6013c02587650dd252fa048c079027e2a84048834b069a0ddc1ef9283124e267c1cb4091827e2a8403c8091072f0e5c1e0c85d15390e5e026806f009e01b4025806b17aa1fbc13b83c081230e5c53680c7011e02444ce88af19d10f0604980950ff61d943b386e915210e5e09f839395420e9c794885d1502085e3998a9c827f0134027806b00da01bc025837d042e031c0478091207e0ddc40b873113762a746448c03027e03a4536437d8e56538210bc39b102e26f443e8fc5250506f607d83b480f3085c1be8aa500f22a841cd81bd15221cc454e87831e3e1ba423d82290e6a2a047f6848d07662a245428a9f102e19044de8a8d032621f46c986af242610a453c41bd837a01e61be885310ba2a74393873315222a04263807886fb01bc036806b009e012c0268393153a0df439394e086fb0df410b8aa514ea024c048839707be1ba43b28823071a41321cbc39707262a741be8217154a29d4049809507821ba43d487650c5e1fea1e0c37d0dd20a0c8f88762872f0e4c54e837d14ea085c55280930122226c1e08705041209441fb838d08be248c4e387310e6629f45508a81072e29ec63f806087830df470843978e060e5c7e6817102da130400a43978dde1d6c236852302fa45121c9c37d0726) (ReplayFast.packedGroup 6 0x18f454f4be596de456c5f24bfb8eee41425f8c31706920d1c22a9391037203cc0ce801b003a037a5f5c7b5109524d685a89351b292fa6192928a96df2dbc429810296df2dbc5f2c85d16d52dbe5f4885917ca2dbc50487a90f662d9c433870529ae2bc411a8b091c3e12ca5f4cbe515ae21645b7886729ae2bc45848e1f22612f9656b885d16d62f9438d8b6697cf217403085ff09322e6427186b321692f96419885d16d62f9456b80611b2d2f9642e8be5076637225f2c5fb10362b5c42e8b6b0eca2f941d48bdb1b2d2f962fd881b15ae21745b58abb0732011c42c8b6f07462bc41fb8bbf1392273c481887d1e4a08846838a8d0932297c35984e297c72a3493c46fb935e4342021c0430df52f8623c832497bf20f45e9c8d704852f2e0f4811302a529de53b86e8978330346aa83b50f9e343a5dccd17263924d65fd8bfe863f016c49a41d5863e07525dbc0e7024643125d1c4391e0d2e6624c8fc3228d2b4618b828725150cae30183a7065524ee49d86d8950312644df8f231f862a042e04aa98b0e3d0a552c0890fa64e92513c315144d2a8603f85ba8bef08d46ce432b81da17dc1954a9d81da34dc1d085f7a2860602265c5f70b0e17a42654a91811202149134a8f877609ac3b041b5836a2b7a546c1810b0e09340104a898bba46fc2334a8596621ccc5ae4a81829a011a53dd20b15950ab60319159055a300a02ed1470b122dbc53d87a910222e845b083b317262bf43698fcd0faa01740d4819d211a0f6c4ee92c326622caa53ec4431eb929e6844818094eb03ec7254a71a0061bb2536cc3b235643cc00a4a6981ce0dc2532d08115fd298e07581ae94c318042e0487b82fa21ea041c2770105296618e8a590029297685d941294b310ec3ce4a559986294609988208107020c5c54a4d8b121dc2524c7750ee61b62522c015185e0b6c2354a41a306177251ec861107928e6577857d15e128d61bc88a11a2e13d2518c8570db115862b09120945b25f44c08c6113b22f3404589f78fe21b62387ca0516c224dc5774353a6b62b6c5b3902713dd032656d870f15b100d601a83528097012c06449f380962ee24dac04b136927ae02590a48d3f00d4025869e81af00d402580d681ff00d402580fe93bf00d40259016938f00d40258ee4934b012c01a8ba29343012c01a93c6933b012c01a8c18896700d402584b29333012c01a8e1c932b00d40259474931f00d4025933e87cb012c1f24967809626824b2c04b006a3b221fac04b006a0fd2241c0350096120a44ac035009622524b0c04b006a3df2279c04b006a13ca4a1c03500963f5235fc04b006a1afa49bc03500964332499c03500962692493c04b12c1244e01a804b1265157602580350ab905e601a804b02f1244601a804b1f19243e01a94209213012c01a896687e3012c1f8436780960d9a2c0c0350b0122fe01a804b117d1bd601a86f4920300d4025944c91ff00d480c48bb809600d445d44f5806a012c27a48fb806a012c6c248e3806a012ca51464f8096193a470c03500964fd244bc04b006a225a468c03500964fca45bc04b006a2652457c03500962a3a450c04b006a3be244ec03500964032448c0350096422a1c5c04b0715188e01a804b0c45160e01a8582911b00d48564889806a012c6f34887806a012c5e54885806a012c74648818096378a43bc04b1f1d21ce01a8e7890e3012c01a8c6a90db00d40258eee90d3012c01a886c90cb012c76f400d806a0032431c03510c9218601a886890af00d4431484b806a012c5db483d806a012c44847f1809600d444647dd806a012c43947d9806a012c4434077806a012c03b4797809621c23c9c04b1111016e025805a8e87012c44246fd80962f4a36cc04b11011abe01a88608d170acc85b465f87c23cfa317c79f24cd18660258035140a2bbc56a8b6128ea2c1a30ac04b006a2bac59f89fd15a251d45814613809600d45798b0b1b4a283456c868b16f5165641d8429159916469808e70898f42fc29282188963181c9dd41d586e207541b64421a29a3de21c3ce4515be2dac2be8677070d0fae9788b28872f4bac5c34393a86a358a0ddd41d03750c9e7df85de84d346b403441bb81be0d220c4c937096104d65b58641169902761dd83c3031206ea03ccad30e622d3201cd41d0b2900de072816b035d00d601a8a61013a28e41c28037026a01e201bc03514c2027451c8385188200d4530809d14720e1401c80371b320d6204ec03514c20fac03c809d026b00d453085ab0ae609a204ec03514c20fac09a8a49013a29a401d8a4d0afa00d453082698c323dda09ac09d14d20e4c52a8079006a298434891551cde353451e8a2d064e213c1ce8a5914ca21541f38e0d14b9027603c803514c228c404e8a490b5609a403c85e5006a29848a38134813b00d45308a31026a01e401b809d148217e424c8f650dd62934a688079072629548a387050406060209ac72b14a101e6518803514c204d461f8397006a298403c8a690e6a2904522839314aa21bc43c9063097a303403787a919de20e42148a38872f00d4530873514821cc452e8a4507262954516804719da26c42b7887920c612f42f684e084d31cd45204151897a30343ef870923a6203a09ac0350736298204ec0350e6a298203cca31006a298403c8a490726295439a8a412296)) (q (ReplayFast.packedGroup 6 0x156c24c910709c50d4e4298103050621745c08adb089a08841038329103a0d4c9998042889b1e1c226435395b60e345c083f716fe4d544e494ab1206297a103c28310ba214c081820104420d7c1038b8114222b6c9ad8b0d126e1a741a980c70c7a3de45ac435f949a527a103c85302060a0c42e820104420fdc2fd8329103a2dbc103863d0cc6199c8a68cb324fa318433986770c32161c60e8257228a2c44a7d835e840f040c7d088f1040e2c42478c3f7060210a44338029143252b44f64867885224dc51a80c70ae616ea40ccb052716189621484b287e3022c7a087f08507002c5a48283168e0fc4309c85d16990fc60058c4119710a0e00586d32999002e005885d0c2502863f989ee812b2d5c5838ad507ce0e045fd409381420d5a005c85d012a002c42981030b3623c44cd88672196453c251809315862c449ae83f1103248bc5ae8e170506334c11080b3171222c418483e71cea44221f8c0950016166c86583f081270254005899b0b36432c04983f1a8d64ea2049c00b0126278c598409390a623c4005809510ce166c42e8a2b020615d40498be51c2e0a0c1108eab0166357431289d713aa0c246c48d1718c223bc8b68c7728ee0fc436786cd0212215a049c57510a623c400580951336219c2cd90cb229e28ac0818641012619dc66e8317147d23c604a8867012a0e8c2cd885d10363f8c4d58be51b8623c45ae8c9513c71ccc56a49ab87462a5c18a8bd691e302541d1831510a6040c32088f10cee33744a8883b20ce00c24cdc00b296d23c604a8c0f18c2266a312cb030c2b1ccc566409390a6166c04a800b2196217408185770c82337404987a904ee1c1412882df05b202246df925d04423aac37389ef0eca1894583409590ba0254309c00b18f5025600580950bde217402a86131b01025642e8613012a23c430980950016166c73b861491e32f94320881d10a61864081461597ca002c42981030cee18540ab8dec8c2b002c5f28641103a214c08188f11356356c30a49ab90a6040c1a98b0c91e32bac6ad8af48c2702545f2800b10ba29ec42e94d70016348c5568ab50e66391229cc67710de24ac167896f0c3e316c0b2409590ba166c70b93290442002c1418853020609dc29c859b103a318447893b68017166c4298be710ba20742cd88530016025425045958606238c1c7802b1f762812250cdbb020502564298103103a166c250885d0016385c5f286410c2626ac2ca831d012926ae4d58af8812b214c081859b1c2e2f943208577103a02544e1886f125652d433b89ef211a31c430e861f08361ea4272815d0eb60f5ca7194168c27214c081881d0b36128442e800b1c2e2f940ab8aa70b2b190404a89c310de207430c86130cee1c9c2ca49ab996627246c48903135632fc6b58b57043a2b524d5ce45155a1c9c55e44a190ba128212bc301085252f212ac25504ae26ac170839e894320742cd8c8b19260aac3028853097a528468f917917e60ea4250814513c5324e40e859b1916324c25e94a11a3e303438483a90fae4e847584c93903a166c6458e1717ca19048898cb31392240c649815715862ddc56f821d1ad5324e064912f0e362dca645c85310ba002a244c02b004e169a1bdcdd1050e0dec1ed431f863e1222643c9511e59320691b84c526be47fc2f142839c2e0a0a63cc0a3030e0592638c2771a6229420b3c16718b6212a47fc8ff10793066277803485070a0ca1b8c1898d721644a248ab86ae22ac09d4c5990c223a244ac9511162303c4eb8cf90b46120444a4ba182ee0f5a4b7c08b2192212a264c4c903c5251642e805c926b227436c45f3974231ea2afcd550d5a3482264c7d91191016e2af805b12890176264885d1726017459f873315c5064e62c86a90d1e1a4c49a80151136092c23583a8813702dc945405d80ba17cc6208587228d017642e885300c225bc04d88530bfe064c4df849929de1bac5718bdb229a26bc1d485c100ba047a4b7c09b12de441c1d18ae3188217fc0c9849929de1bac5fa914d135e21ac02e85c09883214c5f3c85d00c1026e04d885312de082e8838be68137214c04d8e9710ba38e204dcb1516c22b1c08288531736181442e910104162f6c7b28afd01363592540c5ff150130de01d87d50e0a1c0c25d84b70a4e30d616c922084a7080c1294bf7887a0e7a3d5cb9717162e445c186c70f562fda619c08508821e7218cc46f0dcd071e18c81c6983f1e5461b4c1985064f22020ca830081304e473884a97e3067c7df49a5819a035451843938c7a031c8cb419b82a6066ca2e42678976159c270413d87262dc45f28b6d0736205c4de887d13622f1c437842d20ba20ec22e81c3027a09841ad413d97ca2db41cd8817137a21f45b8842d141226c44378db520ba116c1f38b1f07be117441d8673116622845788b55137632242cd8b0904ce04f455d4267862e17c408e858d0742287c2f091e7068e414c1148bf0827b099c09e439397ca2db41cd881716e226c44378b550726225c5ee842b16ce20e43d48c0d0e6a2cca1c9cbe516da0e6c40b89b318c22dc44d8886f1412292c41d883721922c7c20d87a9134a2bc41c985111f7242ec5b48dd127d90e4e20d8b7117ca2db440b89b318c2282446883f91c0a1dd41c98b68934b205c4d98c61179a331c4d28bbe98170fe40468e0497ff) (ReplayFast.packedGroup 6 0xe145b58817136631844d8886f137a21f415d8429179a26b41fc8c1111ba20cc504813d04b61b6437e88f311ee1a0c03889e0935b116c4118459104a43f44d6888c95af17948e04abb951a341a52fc0650bfa03ac2e08a73093d21d61a481c703024c221e0d14d01cb06041e080e48fd32d143f48ad686af0d5c5f28b6d16aa282443a8bcd0475285e5f28b6d13ef1c7c56b49e583020f0430a49ab850a36fa49dc73515ad1ab63568806911f0c7436586cd97e20f72259c3f709660c0494444fb80ce01942fe914d0d7a14848e090bf03010d0e1808434809f0a1413f8343002a13ec89e804e89e31d2c3a686cd0a2a14f449d84f08fff2f945b6873115ad1fa65f28b6d0e6a1c7c3958b3316ce03dc5b247bb8efa1bf21acc18118ce18521abcbe506ae2db2163cbe506b22db215dc85516e107ce0f98272830f2fc41ea416787c20c0c49289231206245c19883bb1a260b1c0df80a3030e059a0d9c3e106060e444eb89d513ba240c48b887d199a0cc41dd8d1308b60a6422c8265031a0aec0d980a3111d16b60028c2c86bf23d4179425b97ca2db412d89c911660d6640b835787362b5a12dcbe516da192412d8be516da19246378b1f0a220d5c1bb839d157640a417c8b6486af2f945b6864918de2c7c18b88171366303c410851d0b4215cc40943238c920e4454f88170a3a367c4d942f997ca2db43958ad684b7331c578423b902e26c4167936113ed04ee180881713622f1c437843513663244630892f1eb627441ac835702762ae49b0890710ee1b4209dc817137632244d98c910602034c9a08cb50276096c4d5414d86464a920a5c14107b105268d587048283226c14540f7a40e017602e849929de45342fc85c080bb1264a7786eb17564f4c3828db910220ecc2d6814101ee0174075931b1f9a29f47b8405d90220ecc24c94ef0dd62eac9e987050b5a050407b8bb3018e26bc2c385890302011c0178f0509c606a41ed855b00ba21641d7405d86ee1ea43b292810faa0ebc081805d17ca08848e489e514be2bbc84682f11e6627620a0c4990f3e1ffc07587ba81ef16b424c86eb175626bc408821107660504118835f1e0a449c07b83dd109e41d411d80c724ee0ccc5f78efa82832eac1d982f910a626fc0a483a9029a052c0a08a171f990be624c94ef0dd62eac9e9870505f216b40638db9030220441d98765224e03dc5eb81491f9a4b540758f1720ea49cc6c3823a829316b424c94ef0dd62eac9e987051b72161c2c4818107661fa4940886b0cf200bc5fa81491ba92f5e24c86eb29de4f4c1d98c3728724a04435802f1956138c0a486951ba903de2d680c7093253bc3758bab27a61c146dc912704220ecc3b28fe105c603dc2718047046203ac61c8fcd0fd211045eb8b9715fa2cac1f08c3097af118c22340f7839a07447ec89af195603dc1ed840b08912ece49c849929de1bac12693d3030234da1b5c36b1d9d2eae24c818116df08a43754ac38ec21d7497285511d612a9e9ca87aa9543217c2fd81812165297e1008aca949b1f1c403495d83ae4a5a072c1810b7216ec24a80e500d118560c08aa08a7f19144ae44df808e26fc2ff84991732137c1d48587096a48021afc3a9137d02ce42e80b31606185458840b398d6002c58285fb162202cc56689bf07522f6c3938b0a81670d7c30180b310350d7e582811f801631aa059cacd074e2b9c42c8b15016600ec58b885d16221c9c585844d06be0882059c8590c062b3442e8b110e4e2c2c42980b30a7e047c60b8fcc81672b341d38ae710b22c5442e8b110e4e2c2c3018b090c32214c58b844d044202cc86c90d712da2c1c54882511d4e29dc4ea876517a102ce301914d29de16dc2d780b293c716ec2dc80eb0936491229fc3b300c1082e6598bb307ee22d479d8337101a0c1430f861d193e061c29f820a84bf3184496825e863f2b5c01d8ae480030024000831e92bb25744e490f6935b26b4322864114021bf24d6ca09168a192437e41b788b206dc22f41f18e8607c481849ab8c9619246488c0f0b4a0ccc198846103ee0ff481887428d3b17b434e499b852e1f1c647496b937a21f44d8886f1366318446886d90dfa20e44d088c51f2d23c69128b428d3b12f4677917926be48c231fcd0513bd18660218c6a8bcf12642fc856f0f75160e274863f0c390d4e2f3921085074dcc56d420b9966270c495883b085a43241fb896f107a316c2c1861f18f2404c1838164840f214c10589be825b0a1c6e88e23043102ce5d58c3c808702cc021885d1e6a4ef2059c04316e644bc4b540438506217442981030bf60ca440e820706a60804110835f16de010c0598619025a26b49aa871b138621bc846869d15a904b6141820706a6214c081885d0402088440e832906be010c30c8b6f0bf6286456f8b8921a604b437f478783be10b449446ff87ee27244eb8cb310460fc43238a48825b22c434e8a8102591a762c38ecd29551866429810310ba02cc100822106be2dbc1fb85fb065218f4333914d1966025c64f828f1392272c216842b0ce619dc33d897f1316212c473861902ae2d742c38c0908ce3cdca5546198e362b5456e8c1d0ed21b1c4ba84a31f561bfa1a9c2070506217442981030bf60ca440e8b8115b60bc4226822106a60d7c31e8043196602cc5bf89cb0ed2267c3fd94ab1036)))) (q (q (ReplayFast.packedGroup 6 0x44544c193b88047038c0678d3d07a603c484b83170f22074409f87a9040e02cc06380990b6e214ca4f802281e334f418b80cf01e216fc2dc819d27c903c669e848b092603c46ff8c7a81e3033c1e980e30bf60732067c13f01c630f469e8317019e1d541ec82b5007a2f64078848f09261ff43d340f18b7e16e40d493e4819f30f469e812b019e03c424783c900d1033e61e812b1a7a0c5c020c0c7013234f418b81d1027e1ea410380b310a62164067802382061c3c09e8853020619dc6348317040e02cca48813d10a6040c635831705fe081c059883f067a214c0818c6b10ba008c0208a0711e504ae071813f187a34f418b82ff03a21ea410380b3043206a40d580eb03460f6409582850eb20d7423685b510a6040c193801503b619cc42e9347106e0bec4eb8d171fe208d438443278aae152c35e42198bf6496a0e8c2070b0e074461e85870bd2286c03180650916124c236930d12ad07462c38c3d043207440348d3d091e13fc5f086e7096a130c33041d18432161c54185e901c609fc19385b91b2a07441e4c32508de4aea193c0e30b0e17a410c83271f5e0c9495d84730d52176a193c0e30b0e17a410c8327079234f495c432784fe0f541ec832525762f3c23983268433161c54185e9027e038c10380b30eaa1d4c8d4928b1ac630f41ec81cd0f2237fc7e68945079a18f410c8be10b7a130c06392df22250f362f485870b7208662458c7a839b018c84b8a36827f04fc0e6832501c60e7c13f818104321d6c5d884ff00d20d762fd8a1a84330734192821908da038c1cf8181293a04fc13f914c843304fc3ab81cd064a390c23c848b18d6207442e9292839b038c1cf928a827f038c1cf813f039a280c19241cd9a7a05f41ee413f81c60e7c0e6813f03a334f405a83dc827f04fc0e680e3073e060418b83250ec611bc2dc860301323c14876413f839a031c0718207016618f484b821900d21d7415a87911bfe3f341ea83d9128a0c5c7df8f0510a61d8c09f8c4902064b7ca4789f6839b07440e682198a6214943af41cd81c6074484b81cc83a3038c1cf81810b7616fc2ff877124dd0736071839f030201a461e91610182282c078c5fb0b79038e07183cf2516038c1e88a830b120f3c69e81d1040e176429388531db9038e1ae83cd050e4bdc22580e3043242fc1b2923d271e14848ee8015039a2822071c3cd25ee2f64071941718a6388c1ae844b050e007c10388531dba142c2938ee90bb21ff450492e529c603dc078444b850e00f426343cd840e2fa469e83cd1326112c2ec876308de11cc85a86a92081264e42c8be91a7a0f340c0841b040e25144c987630ec21ea42ec87650ffa021c0e681d90882040c2fd93b90c7a16e4245848f01e228224c9c94517d234f40c080e306ba106c10380b308de14144c981030bf643842de863d018e27de272813d25be2bbc51c867711fa27ba4c9c441087e264a071c35d10b2106c1038d6303022b4497b83df2176101407187a923ba17640e68441020620e44ea8c6113ee131c85f8521141317ec35e49f78a8625122ecd46f20550d762c4835d0076081c8158e030b1245eca018c3c840f1764999820693c31e747df8063033e4ba24b5c1ad083104b6a0b812c8eef519c0eb91408c0b08243668dde840f214c1038c6a8b63161c18e8d3d1506048a1bdc0f71575081e08185d90bf616c4103885d0c0a31745bb89e10bb20c74409858706f518162ec85fb18ba03dc5468040840f1764302885d040e52aa302c5d9008616c42fd8c5d15e517ce42e85f28b631b4c2ec881d027a040c18e88150c0a1ddc4b5885d004628645ae8adf0b624ce433b8af9043a0fdc4f08bbf1bae270c20d886f1256423410587a9010618f41cf8d3d154127862ec87651ad204ca4b5c85d29311dde08187ef0c0a52643bb86d30bb217ec62e837b8fde207409e85d9063a2054a5a88f3010635a440994e30302505c1bd48f3a11a27546308bbf2965181636985d90bf60c742c38b3510ba31ec62b93d12932011c2af45d990a623cc70b85d9200e0c74409885d128a002c5698b4d0c0a0e8c4f0872700c22d1a302c94500162d34569881b0c0a25aa4d6cb2f10ba26b24f0c00b15a61c9c8728b468bb323cc4a285ef063a002c62e8aed0c321764a5082c9102526b63998b4c92d71ccc597493b8426218a498c087010a296247bce1726ad23ce40e8c6a9197009c01483368aa3088459444e989de13a451840e59b5a039222bcde50ec21d7422785510d9501ae2df806b09361b949f54093814a024a148c423111a115c62d86fd05223bb23ffc3a1062a003c90b8aa28fd309344e9935f18ca037a341c93110951606183886087df457c8c143578b02232a17cc77507de3812163d35f050e4e3a15dcdd126a6074c137c19f0035096e0e98c32827309fc6d5410183be040409c413d8ffe04f20e0c1c1038a3a5209ecb6b0576096c09e8b0917ca2db450b8b670d3a24ec599425b84de2da412d87e914122d5416389b3136231844378d351b6a4ebc4c7426f97ca2db45b582f916ca09bc4fb8b6684df1e0c3e38703133615b47c0425b84de2daa09ecb6b04de2dac15d842917ca2db41c287e9102e26f443e89b1178e21bc4d98c610b3628245e6883911ba30444d683f9027a170c6db936106ae25ac165903a827b2f945b687e90b36) (q (ReplayFast.packedGroup 6 0x884021820114f6038c011822110a6040c21180c9008617ec09680171c8a2cec04a8045027e3174059413f9c8a214c08185fb004608841848387020a3e1c06388aa825b0cac42981030046088421185fb155a206c62e837701664c740828d172242275c09e8d110b1204fa00bc5fb18ba008c1108c6b07ce214c08184230da602cc7ef89251242345c4378ce31d0627bc096813d002e1f92071c0e30bf6008c1108c6b10a6040c98a814f15aa2b2c0ab8587082e095c05941578bf62b5456585870c3245e493c414f80460884635885302060324021844d14f5038e2fd8c5d01920cac011822110a6040c2118043005a02cc5158309029e2b7c5ae80e304ee386c2658efe829f03242fd80230442214c08180b31d6a0c241958a2b18d60f9c2118043029e2b540718c5127662b720a7c5fb00460884429810301663ad493180c918d60f9c40a8fdf124221bc6ae93070105032663d804380860ddc4df40959c8a0e6456f40438bf6206c011822118d6010c1f380948087053c1d189db074e010c56f8b770192157c0da40c98046088463583e71432214c08180b31d562d743d7890b1a2e318448b892513ae3fe47eb89c108b636d44f7851f03220a4204ac8530046053c1d18eab01660e9c021822118d6040c0648157012903260118221029e0e8c059830913b6010c63588530206157c67589a90191055e0ab8aad15b24c7479e944e82af2fec4d48abd177224920a7c04310a6008c25040438bf631ac5ed80f7008649fa071c85d0b0e17bc63d80e3027f498c98340f184922452071c0230442214c081820114f5018610282a6804721740114055982609ca011c0e3293220540308c6b040e02cc214813f13ae27544ee89031a2e22c4630887d01e201540a78023060232cc1bc83f7204e42841db8a93053212cc31e8c07047e13d4111886706ae3b42011c02310ba44d20a7c207016610a409f89d71a2e22c40788055004604cc071832b09be038ca5b40558016081c0598429106601540718e1714022d246e1860b09ea2bb497d802301c6522c70b8055040e3a5c77940f1840e02cc21480f1027f038c011885d278904b65ba832b158103c64ea8c610016081c05984291066038c02a80231042208c0cb83f901e2385ca458b4514022d2c5a1922d1ec6191427790e7006a1d0a078c9d518c2208c1fc8821032e0f7c31e8bbf130e275c4bf8207016610a409685fb01e104b631e883301c6015401183b1291a2bd457b8af315de27c4363897515023d8c575851509561b6408fd40d190503c602a80e301e22a0486c94ab0c2a071c077862e81e3038c42e93bc80ab217407182ab01c652dc68f805501e2081c1d4885919150156078885310ba156402a40f1827e007c24980f106563982078c5e9027e161c24985bd1436358c04c40e381e2047c3b2812d01c6081c07b86e7092604bc09fc32514fd04be53b896d15220942096c11f004604cc635412b86021bd208fc11f040e02cc42981030046038c42e82770bf603c409580f710360ea42c9896d0c4e08d44eb8d17110629ea095c0e30be6047c09e820710a6040c01180e310ba09dc63585fb01e2206c1d4814f11e6055a08fc0e310ba214c01185890ca2527c541925310f61a242368bf281e3038c0118859062e251408f80f108a604f208fc7650fca04ca078c2070166214c08180e3025e28ac42c885d004609dc2fd894502564dec4eb89d913ba345c4cf887d027e445431e819301e2047c0e490d91c8e08d4429810308520d6c0828e45155a0bc409641c990ba04fc63d41938392038c42e85fb10a6081c097802321b218542a981932905072642e8c7a827f008c42c80e310ba214c081820702564dec4ea8c610c1e04bc4a2946910460f7c09f86791516154c9028015186a3fa209fc859128a038c42e82070166214c08180230bf62f6c095812f28d231c4323864526f627546308823130e275c68b827707f204fc5c48a1916ba39145bb87431d3e30645fc413f90b2251401180e310ba214c0818207016604ac9bd89d518c204bc51585fb17b6208c1fc842918e218f44f281ef13ba21f44ec899f130e09dc1d8812d05e24bcc4f68add2022012c4768c04825b1fec22e855b03ba2822095c60f10a6040c071885d0bf6081c09786730cee047c5ed94691db62b543938b5c823f21740788a8515a903c60718207025e161c10b92012081038e08f8ad310ba2d343998727165e0f145a3406190a622a2011c023025621744298061040e02cc0118e17027a04b4095813f10ba038c02a91791dd6300466482c881c704ac09f82070166008c70b813d025a206c1bb8853020610a463580e30de21b4c0058a01168623dc4f789d713ba240c43e84b315da03c46b1412d90a6040c2148c6b001617bc096413f98d6002c0118b4915a61c6c309412d8c1215845a1412b98d6002c0118b4715a621743938b4c81e3094401040e3850a41ec8f89188819f23bc31081f708d22182020cc3523da0f62011c0e3004606049a985891ba2067c00d81c908960aec2fd88590d7a010485d852b0a4242fa020d3531ba2067c0964023987a033c0718d3d07a6008c3b0846f0082425c7814041819e34f41e980230ec211bc18b85fb008216f2011c0cf1a7a0f4c0e8813f0f52038c103876501e2425c3c88023128a18f44298ffd0206) (ReplayFast.packedGroup 6 0x142409e45018a0204f22accd930279152e2c7813c8a63162409e405d90160172297c57d112914a6465892686ff10a451a434386fe0d0a293c783133514861f085948a2b007c53b43f58aee22b2015c02b07e9136e30384da8707483c0e740dda6be0372057c5f9015d01ae337806a86d715dc2c1436986d20daa080c383020113fe01389a489eb03dc5cc44b181ce4b4207fc4b109b1000e00180fe89bf00a44b244d18056250a265c06726b1131e91f81c88943245492f43538b860d4a247c029136911fe18e86ca88f3161c6a6446f8c02305a229c5f91ba911362fe90aa8897162c812444789a2081a20bc59703a10fae3368f6c87b346840e443d38f1a257a1e8cd4f11510f3ea2481f4879b368445443c988da14a21e2ce2f04190efe31b813c876f18ec09e43af8e3a2baa1d6c14707571c6c10640dda30603721d4c2d506e9002e0058ed6874f002c43a43a38016449a1c3c00b07d50de600589f28697002c1a5435d80163c4a1abc00b25b50cf6005915c8657002c22340538016014a17dc00b1c290b260058a328577002c9f842a7801650fa151c00b1d250a2e005934e84f7002c9ca4277801649d2137c00b2455096e0059268847f002c6944221801649da10cc00b0759085e00583ae841b002c570420780162872100c00b171507de00583aa83eb002c58941d180162e420e7c00b172d07360058b3c8393002c5af41b580162d3a0c9c00b15f5061e0058ac4828f002c5c1414380162de2094c61d0c4206fc88540fb801616145cb40b58d424d7c82d884880bb1b0c3628910807710f418e803b016a021402e8375178a0b641ea83dd1fde067c00e405d816a0c74409800b00ba00ec044843d111e0b7442a8281017e11d47858b9e816b0c7421e818707ae0f7c05a803b01f604a4135805d028e050c3d481f4828f0c7401d843d016a03ec3028a6f030e0f5c1ef837700ba051c2c24187863a00ec21e80b501f61814094826b040a073c7df924700ca06748c3929503ea002c02e87d323022a9c5cb4147826638120a1c00b172e2e2c8c58b7881f71e740a18186816b0c74409800b00ba492c005831d087a017401d8ca10f3a030c05a828b07aa067c00e825b22821f3476040b5887a328418e805d0076018c00e825b22821f34058c00b1d81017621e831d00ba0dd40588ddf1a5631fc16c8df900c2204c3768471018502c618e843d00ba0dd4058820905b20f2c3ce40b1863a10f402e836f10aa051c15a87a30a5e02c465080fb0dd502c6005803b063a10f442a83dd206a07340cf801d016a030c0a382b50f4614bca6f83df00ba0dbc1bb81930b7e02c209ac03b10663ab409a88171366318441289911bde0a8a09ac00b0269051e42a831d087a0f7402e836f0076072481a81cd036902c60a380b083930c7421e805d06de32840dac0fb0dd104d65c58b91236234545a740fb867e1bea02ec43d063a00ec02e86cd07a9017642a831d007610f402e814305ba0b6409a83d707be29bc8a0867304d6064c35486ab0d22002c1bb803b01f6045486c81470e0a1eaa0a3c8171366318441281b5132103ee0058377010a03ec01d813d22760ebca1c86150f56205c4d989b118c221e44128e3111e104d602e803b1f7e0684989815d063a10f40a182d914de0ddc16e91410ce6064c09e883310aa1aac34890d9192e3ab41d08147102e26cc496861f026a06d6398916e828f002c01d813d17162e449ca91b121f237ba0a1c79d0516018c7df405d887a0c7401d812905020172094d20d0399017618e803b087a181442a8143145e04a40928777285601747a44129863a00ec21e860514de050c1d08a2f0d2a450442a820504f6005409491550ba6051c8e390bb064e14b4a6f86ec828f31fc07981c682871a548a0827b063a00ec21e860514de072408c8143028e06d400a41c980160c7401d843d0c0a0ebc5374193887a0c7401d8193039245040e881cd05021a520e8c00b063a10f40e88375172e07dc127922883ef07240fac6952281074621e831d0076278400580fb039245043398193172e10f418e803b0112223c16c827914de0ddc0e88f0d26263efc0d0869116c244ec368814721b22d420e8c03b087a022444782d914de09e40e4914103a210641d085d51a6d074600581c9007610f4044888f05b229bc1bb827901f645043398b97035206b40fa8115023a051c86c81d083eb03ec2ea800b0ce62e5c355869118ea07465b086d116a107260c9843d063a07240e881f50f3a0b741ee41f580763efc031819f1b5e34aa0e8c00b172e10f418e83751d621f4c3ef93a68393064c21e831d0076073410481c906e907361ea826f07b907260c991b5170a0b7400a87d308fd06d6193896b041a006c63f4193887a00ec04380850326075c447914100c206d43fe86e8832710f418e8375032645048e681d303e9064e0c987cd036b2e4c571800b0e622e5a0c9c087010a21543f34157864a2e82027c75d009e1d6a06ec0dd28b9053e34a8848827f1a54901412d8fba265a081c00b143a2ca45c5816302be13a2071c391225103265748725165502ce005885e812b002c67f8b5e80873d443af4023807604f200bc161077d002e011822110a6040c635800b002e2b4c0218aed082e248c79286128087005c635800b15a6207464589ac802f217442981030046))) (q (q (ReplayFast.packedGroup 6 0xf540dc83db1dba29140ba817d00d213f42b684910a650cce08387650206024c07e93cf062e1ba437382050c5e09660ba942d02f9041e3b28103012603f44af93ce81fb160c20040938206036c0da81f50402081c3b285770126073c253813503a2213c454828b203a275c6c480fd0326100431e8dab0cd208ac5f6929481fb40744ee887d0aee27544d389d71a2e240c3b5876d06023e844418cd1125e39ac74784ff0c721bf41998857118a123c12c810701fa3e5a253c09310b6073a152c2a505ea113a239c4830399024e23988a901b606d43208201026615dc08183b1040e1d94145838101261cf4373847b094e29245e683fb13921a8c6c4818d0b4d129e3df889d138e19f447e4093851622a432087750aee07d41038765012e20e41fd89d713aa1b9c5248d891a2e24b44d3847b10a2169c04984e9201511ce42a862682df05bc1df427188e63c820afc91913ae057a081c3870aa2036c0da81f50402081c20e810303260e8c1f08271026a189c0e886d3039e1db43b5884f1152020c80e8e1b13ae240c74d8e9107cb411c45f427182060e8c0c981f50aa21074100885b279e073c36980051246275442a8237839e07d410388a91142004c48184b2830b16240c2410382061a320afc3bd077605840af873f04e21b64420867b0fe1040e3b281030dd106160ae85d4820707d42a8841d070e036c0da8201040e08341c081030c4e07440e7876d0ed60bc442788a90106407470d89d713ba08dc68b8e9b10fa45b44e0818f08ba0f9436c88c510ae03f49694103841a08a41c3855101b606d4100818510b6073c081941d07ce204c2ac864110aa182439d8356830b07d420e8147054e1b1c7de8d170aee275c01180131151040e3b2867081b707d410082070eca166c34481cd0d1a040c42d81cf030a0ca46a586e91a8e499c8d78229041a0e04a0e807f0306060404f8421074e46e41b381c92176061c44f81050aa20e1c02280db083a22aa13bc72104190616346810310b6073c0c983a3030a07c642a88a8830b07d418082070eca10a4733899882071a340fa82010eca189c0e881cf109e1994454828b203a275c4818d170d2a1a6c24d93eb0d1a1d9431381cf0cca080442788a903a20a2c80e89d7120607d468b86950d36126c4ee887d13aa245c4ec80830ed61db43698689039a064c1d1888319a2040c84880c71062064c10383df2336116c22c8277066e0bc40c281f0820708043b2884f115219943b685310302161c41881ef03920f7c8cd81050cee116c22c82bd04ee1fe40bc8103094e151a34dc5c10b72031c53386ed1062064c1d18a568d2b19942f285fd0392061c6718d830aa210040c946898d121a369e7885b02691a263b283b28d0f0f842a8467984320d22338cf150dcd14961db85d50a4a2532328c325002a33f444d86508b27043c64c859314d9175e9d4881319de175c6504661900e0f24373465d8a96341a02ac2c500a9196e2c38e688cb30f7c1fb8831039d195e2988d068cab2344009465386920d1c079862e87df4d7c73685dd1ff60fba328c17d07b918ee2a588128c731db43b586d88c6f1d4431ac4e50bb118ce49594ce8c5f4e44a0980608c57021403081b88c2b227441c42df862a0e842c682df143e04746d387e88a9b176480d813c8a27064c0fa83a30a2515260c984a1871a083200bc73f002e2272221cf1109410ce6a228f6915bd00664278018851b29f43ef91cb190104d610081d10ece050a05aca67062a1b9c2388033017e20c419c836e8033153430a8019108a02d4222844314fa00ec3b2828d1a6e315438184750a9204d48d78aa4826b04d472341d583aa02fc1b8413588ea0c541b0824d030202e48d2849d249e0d2205ac44314fa131491b80b50e19006630a8315026a0062146c855248504d68e58f93109244e48348014803318542a688550032093c34a8019049a34dc0c0803b062a21243ef87011d624694962847b08e2011c01f80c306de076c1bb86b90d7613841c18627026a205c40f93371365006601d8765062a006440992cf0302212489c87cd248611ac11486ef051a463a00cc0230032166469b4019862a0dd469b8019017d189e100876903a1153630a87d521e61532310cb61039e01f45a8454d8eca1f543ae8321062a478c34a813f002a45042a690eb2292340438682a906c20d1a30ac61510aa2be230cc1331ff1185698781928c2712f46778a428bcf179c2378c3884bf19042bb825e8c1f4ca481c460b8212218a304c5771fa240e21c0cba503ea0e041064149985e0522302c24d12710b7e50f82df0b19180e0f585850d790176404805c8a5f19dc29745ff8b0e2eea094c80d0251118640584608bf715dc73944db92a633d21b4c54f09b505fe0bf8142809f0d94027406b94ce01aa1b1c36306d107961d081e488f31a3c23c45f380c653ea2f7c60f0d4917a630786708037183c00d401d8c1e00722ccc60f0b31142e307850a8a1f183c287413d8c7204f22ecc6330279175631a813c82fb05f409e417382e604f22e9c659027916d632e813c82df05bc09e417582ea04f20bdc17b0279165e315813c8b2b196c09e44fd89fa04f22c9c69b0279163e346813c8b171a2409e45898d0e04f22c2c6570279160e32a813c8ac3194c09e455f8ca204f2283c507027913e627c813c8a13) (ReplayFast.packedGroup 6 0x6d41068193071a084423f85d928e615420f3cd4724f100de2f487650126216c9e786550886066437385470bce352c54680690cb2079c67780368a8f1d9442d93cf012617a432a85470f9a1b9c2b688a9010e066433488110ce21c0484185d124ba4e4c26a857115161af22e8c6930ba21af2338c1b50eca024c42d93cf0bd2195404381cf0e1233bc03680ad0ab119a63b2809310b64f3c2f486e70cb21c2469b93d28cb311b493c456d8eca024c42d93cf0bd220042a340379a8e00da2a3c655010a021c17b88070ade15b435b86e70a8e2a1c59a4655a35643cc00a85692846201a2f4c85b1a824f3a056c0ad0391110e42d93cf0eca110c374457188da0f24380849d06ea155626a895c892346ac38190f318aa3092221c85b279e024c3b282b10922110c24186e688871d94049885b279e12440e482b1088606d40e78087010a018426c83291a6e08a400c8559115202b632080ac89b3021c2098419063a1362248c4430d3a30ec536869309221b9a26cc2bb28d912460928491093a2a1c6324491a49e388c24882bb219634ca253c33f06dd120e8d5870321e6315492e84c11ad9110e2f38d4717c5066642d81990ad21d949e784830d52110a241c0890f9e201c15682f68887215445481990112021c049814700161ac426c84830abe199c33184a7194e110a241c2010126066442a81471152002c35886b509b2073436381cf0ee61dd429a863d040e06d42bc8d89116225fc2aa857711de17a42b881c90c66120c0c383a1023a46ca319c1ef03f64d7c6f48c828ae319dc9bb4555840e08040cc853510aa22a40e787750ee6051c0da85791b1218f40058357279e024c2b083e50caa073c4548207032609ec19e8097085610b444b87f11e32292226cc201028e1b1c42a88a90016073c3b98775279e06642b485350c7a024c10387650bce06d41ab8579063a3624319856107ca19540c9827b067a025c20d842d0a6a02241038765041a434ca7e88970fe2201c2ba8a490aaa03542b884d88cab18f4115865d0dd64a540e4847b018e15d42d346338c7a0d5c0da8535011209e42bb88ef0bd20bdc403855509c2136402384970c370e8481445e9839e22a487f819304f632cc1838305067a025c4e5867d0856262c02a837909de1d422bcc9c913ae1952267c5770d8e36244bf88ef090616840fd84cf1905129e0e681c905b315f48468677265d06663548198815b08040da8093015a073a0ccc19903e109e603380630bd106662538199051a216c0e781c9036a18f40498351040202b42b083e504f232cc4128c6f03260f7c867855104560aec94a834714763eba13cc0930402073c05682d90cfe1a0441985751392270c6c482790aa20d5c39d9411235e064a13cc207063a0aec7d7817b002a0ae413c87f108fe292485d8f1903250b660e788332136154418e82bb1f5e05ec00a827905ea11fc1ef833d0f52002c12782e4815b15d410386772136154418e82bb0af2064c23a83df07f62924428860913ae2754458892d28a2187c30e8741125e02b40b281b120e200540c382d907424c6c1a44609a192271a23ac67711b211d441245798cee0fdc65988d908eb18cc4e1419983320a3642d93ce8333216c0cc41a18bc211d402441998126129c31e82010eca073c2bc83e5034200545368855028e22a40058357063a0aec146811d030e182430d86b10bb6128c35981988c7311ac10b461b802a4d7c1409351212e11fc235939e83330ae40da82070eca066416e9368833343fc36385770ee61dd431c8c83033247bc41b41998eea19ec33e80770fe223b45248fab07f62f3406881e1139627340cc898b0c361d4231cc57712fa28b433d94508c130b84169852d8d66201a146c37504924d7c35885dc83431d9404984a70af20f940e7863d04020214092828d034217a429688551152002c1ab831d05760dd412986ec834306c431e82070306079c0d08a4903b60aec22285511152227487f428d812604940d884a70eca073c31e8201040e18240c181e7034229240ed841b05760a342a888a907ce227404b46098af20f9460f85e88af318f40338063194e17a494681870af21ac459a4579804622a403381cf036a0054536800b06ae0c7415d827907aa0f7c15890bb104a064c4e480d3071e36244818331101a3a8c2d344a78c7a024c3b2855f0cca199c331914d279e179c2bc8e6f194e17942538b3514da01240288c850b7a08ac04c45798bce15e40e481cf10aa22a433b883713aa3184659895f032515e63d48547001607c22a3c9fb0dcd129e33186670cca329c8b343e58ac2161403443cb89c215547db4333a4f653e2083c17b0b1e040e1eb88110ba9036e2b988090af615e42ec84e50ea23eac0fc8c5881271a340fa810303260c041d1809300460a2c10088a901b606d410387650da6041c0e7858310b619640e88083203a1db43b58e1b13ae240c74d8e8f07c9041e0c98301040e1dd43b9827b1142189449b89031d36411c06a88be8207024c08185610b0a041c034410386661d94081809301fa4f3c06d90bb0796129c37344b391ca0ae413944a7892e148c24884a7219605f2253c31700460f7409e83bf0ab231b41149248879742ec1e586e70a4604f41df85590b1e162c1148209248d0cce3b28103012603f40e78627279e0c5c01181070666)) (q (ReplayFast.packedGroup 6 0x22a40e48423010102d611482208037039c68382bb233620c41eb862b0b0619ac00d80c28067000409a8627039e024c3b28089006602d40cc8db90dce09343748497091a018407382610aa2341c8cd80c307b509861d8876504421a5c0078dab106106660a3800104c502d60008627109e073a019c0010c4e073c42787650126000409a8627039e051401940319c8200c2019c1d10332166c28a86e90dce00cc91a8221016a34da019cd0708e200cc24e84011bb905160498001028a09dc13085650bda0c6c08e91c285031ccc0e6427783a2131425c8199828e1c640e64145800207440a2819883df4cec0f74273828e098e1d581d08333000431381cf109e2fcc0008627039e213c3f1819904c103c62ef83750bc203c49af4261839a0834000873303a107bea64836e833300040e88c0d0759051606884bd075903460e88037839a1ccc106400181261d940cc8037028a0a3400081ef009206d442a80d080934a342f385e51ef22cd486c85db226e01242b486bc81a300dc454800b0eca024c0cc8145051a216c0008201039e1dd40f7928d030e1dcc0a380d104c625fc13982611906128c2ed85ed03cd0986103828113160d4413b8d5d13ba21f4130428193962764468883884ef176427286c7040e09dc3a888ed11d20b0c0fc879311ae01dc12183fb07321e1a139c2010126066401b8147028a0a343b2885b039e00043ba81ef251a061c454800b01a2098c4bf86c7040e09cc4ea89dd18c2261c43e8bcd149223941408c8304c209da140c4a30952176c2f681cc84ef3eac31b426187ce108c130820c80eb01d436385410a7a320c3a88fab03f20f9c211824304c30e64130845884e73574683855084c71dcc3ba86c7040e26244e489d70af22f346ae8839106e14d403a853d1492154443b875111ca09ac7d5827308fe320c0ff83df12fa32446588d6303250346454928d030e073c3b98775040e034413189d71e8215e2131c577251a061c36382071b1225fc4778263166a176c3198015097211ca131c641040e17b426781cc81a3073c45487730eea081c15c82630cfa19ec2bc87f11b122924068903684c7073c3208577115233746e941ef90b6073c0a382010ce61a4448a85891152002c6e989d503de06d42bb864106ae10e4a2882d105ba1ab20f7c68f0bce17947bc85b921b201447889264800300dc1468001036a02ae0a385e703cd000642a88a90392024c01b828d10b6073c0f7867304021b4c0a382070016374c4eb89d5116231849bb8bcd06ce02ac3558000815725643f78736800307240a38dd313ae22c49bb81cd0ade09dc79785511ba6275c4589377039a27546308bcd120615d472487730eea1b4c1a8820701fe138424b804702620004256861b032609ec1c6830509fe0c1c26f83368003374c4ea8c61179a292445189d711624ddc2ba8e490b9e0004055842d021907be01b8201012606640a2828d10b6051c1a888551152002c106826303de06d2131c5e7047107be106814703de08e639081cc83df073c454820d04ee15440e487730eea1b4c0a386c7040e1d94266856f0472128c25684af01fe15e423d848d1b120a8c131801313aa31845e6836703de2184183809f1c7a064a0f7c57503de07c432085a084c7154445481cf0ee61dd4103842b085a23443f889c3149221bc131908d03de07c211cc207028e073c3ba8773039222a416a85750d8e320c11c82d90af20a0415142d99152081c0e787750ee60b5464182390aea19fc72482818502000216ac98112fe27643e08578850322a4216842b0aea073c3ba86c7040e098c5248ebd0fe1098e454842d039e192c1fd8bcd11b20cf44e5867f1316176402a93c280031dcc3ba801313ae27544ee8d8912fe318443e8c83179a098413182391492408c22c8899103e029400085a684ef07240a386c7040e0f9c2118d5d13ae27544ee897f18c221f439081cd0bce06d41518bcd06220c3c5248857095a320c130826308b1094e0e681c905b207c60be85d4828b216c9e781450eca0664049820110b6073c3b98775006e15a429a808910aa216c0e788a9001608040a382070dd21b9c108806108e207c405f928504520bdc1068193100e1c842ab81cd0bce4e4c0da80690af2240c6b581870c0e51620f8c6e90112051c12986e708e21ba42b48855115220441ba8371083648d441c89d518c2083439081cd0bce4e4c18d81b503e2166494282290b1601a410b86070c0507c640885590186354c81c4145806e024c42a88a90016051c3b2885b039e051400a87ed04ee073c42a88a910221ba403081f10aa218ac90682b1094e13620f8c1f11ab909de42a88a908360aec41c855103e3275413b8005039a064c2b791af274905160a3814505aa0b8c13b94d3039905160a3814503cf09dc0e64145902215bc373847103ce201c16882d306ea0db405f86390c0e04740a28fb683cf204416e82e106ea0db405f86390c0e04740a283ca815b4d7c14092fd04923c1c08e8638806f080442d93cf039e17a401b91af044e09ec0568573030215649af81b50392190423a81f0815b216c9e78765012602b432c86e6815b216c9e785e90eca024c32a8085010e073c38187cd1152079c0da8443122a02b42c744438eca024c0cc885b279e17a432a8037235e073c221808500c2021c3738d8d03ce) (ReplayFast.packedGroup 6 0x3e12072c06b030a03940f0419d82ea317a0c2c66500d606140ce84110f220aa41a085bf23ea07520cec1a9033e16fc7a7813c830b19940c28f4f033a10320c2c54d23761762095c9ef1a590396332806b0d56103c1ac402f909e216c072802f016203dc24c846f18be0d2a072c85b005e17f403583a30cca0ce40fa828b1152064c17780e50aa204ac0e48eb51552196c07594250f2210446d482a90682112c3ae938f0ec21ea428581851d0104ae0358339032600bc14588a90cca0e8c2fe81f505de03942a881d118f604ac29886771ed60832095c06b0cca37cc6d4878908960f8418085fd074644cc26780c701c209f43ae87a9251e509a072c5fd0cca29cc07281c90b0e2aa454180e081cb07d42fe806b074619940728df30f12278c8cd8531093627bc60a869a81cb17f43328a7303260c0410381310b36050c52f94250f220f7c8cd80e513de19dc87389d713ba3594361890310fa04240958331031a116a177c30105de07440418e1b046a073438c814718f600844f143419e9e1d82177c58713c631ea104c7a91856509a0decd2f28bd039628084df217e038204ccc2b0ba100be42d80990bf201ac1d1866501ca07d414588a9030e07440c981bd039234ec7828209005e15441f08c07147e39f43398d55028d08267a38f4509160fac2c38209068252bc9eb41bd83260c040c385f90cca3a7c4858d171922275c80e89ef040214c484880c7005e1a1c19840e5813217e4035866501ca34ec1a980c71e0a13640178eab037a275c27a83cc837b345c17783cf055606f4a0f44f5947e19cc6aa82aa89b301ac1a98f4509160fac2c383a324820bbc10490751d564f5c1a0865f13ad0d069bd9415278908268cd832509b23ec441840e58132082407280f709321e241a540e5879a01ac9a589b106822f1c4378209013217e433280e50bd21c8c31440e5805e16ec36b81810cee268a017cf0509ea06a4204802f01c913d6a1292f700c603921a0cbc710de082404c85f90cca01ac29885b92122122c782813d0baa141c339858f002a0d0451f845286830d041929412841302642fc806b03c20824262c04709e908269a589b110de174492041e18cca14c42dc90911e0a17ea04cc85b0cca01ac19c828b115214542c38d3b0bca08242dc809921b2126c0f084c51be61e2428784ce898b064c0c381f5180e13fa0f0c06b03260f8426285508133161c2dc80c700d6064c0e8818703ea081c1d185cf10620f7c0d48c070a2602640458c111922127c49181e11b511456035819303ea0c040e881870cca07246c181051216345c890891713ae40741008c7b1be61e241ef83411a4e1542287c2a90ec24e3c28544ff8bca161c9e2937b08f219cc54444c58cca161c2f290d91879103e2ec8f05098910368fa85d486b314c42ea85fb23e90d0633284ff2335082629886651a7616240eacf050ba901ae035800f0cda075419d856d0ae1075603581d5109a003c336856d016107b6160889683ab145418a806b001e19b4207840d0a1e0fac24a85f9015e07b41ac85c11a7a216c3c7834103aa09341048ac28c6f2e542118b268aaf2e544f78b5c8a2b213c28a806b080e3aac007866d0ada103c206855710b618dc28783eb015e15cc2d583cd13de19dc4eb893f1a2e1c8c2f444539592114c58b4637801e19b420385310a02153431b451580d607b4287c85b0a29114e5968ce316c507b6007866d081e103424a85f9015e15ac1ac8531003e20bc299850f0a9e021c0f684528c6f19b426f46338a161d8a318c71116f917fe40886788bf704f474585d480d701ac2fd885b016117ee533905680d7199403545158a2a31ea2f5c5df16b62d748248b1c8bbf19dc4f78a4b258241cc59345d18bbe1742035c83110b601ac63d45e98f5e2c9a2efc67726f517465ad8b0716ba10a480e406b8c6201aa2e7d09508da17fa19dc0ed067516566ad8a8d028d15c642d8c7a8adb003c2038a670f32126c53885be86430c843ea8f5e8acb34f4a03834c8aaf14540a1885b03a21c9c10645478b0e17aa28ac66f00d6313c0778c5f27d620c424d8a708a230e6c572433b892a29820e2c1c5067507861ef919b08b2116c28881e111f513fe29884df1e0a04f42ea852323e9137e29885bb0b7e1aac29185d889b31e84267c0691b5a16ec0d4883085130e5415d8288833b165429894251be60674262cf4f0b7d12be28385d8895307343968142894f007c52d8bfd00ca142a23ac641176a17ea239c5010ec1110e3208fc0879705d41d58a5b02f90eae284875a871b001488d42dd8be20b72003c00702c906662f8891503310dc63398677039217c40ccd35f0332290219bd2ed217e00542ac858f0bb10c4628385f3217e0b0a187c7b717d50b563eb82d485fb19cc2ec42e385c61d6a172c75b01820b8e280806885bb245436442d990de34d46db884a85ab141c3ad42d18ef21bf2161c3e50ab20a36283858b0bb109de8e080eb084106662f89178826b05d409e401b8abe14c48a84001800204d400d81b503a20eb40a2c1d1041a03dc1404093931a34dc7888e89190900ce18e83dd02f605f400a824905fa0b9200dc00103a20eb43b28093000204d431381cf028a00cc00d80d0816b0e340c9401b909e1b9c5f986e9092e123425180e7003602d40cc82618ab2204a0ccc84f0aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x7c40d28817136626c4648891710de396c0fd820482c305846c54205902e26c44378d5d14a507ee3d988351d7621c459141a58b061e2405d82ef0dce4874922848d1d86069407388130ab2165c67784d507921af20f8c02f253504265a68b270c6e2be440b8103836626cc41d8d5d1922245c438403381620024068833104ea1ea440b89b110de42341ec4009801a00240198817136221bc3988d1081fb0c5413e8229013329ac854403396ba2c9c31b8817136221bc2ef8d5d278a1ea43829315049a09f2004c3b1001a02c406884cd013203f4019800907b100ce06880b1001a01cc3f18817136221bc039858326de4f14339841b02060bbc204919b0ad6125c29984fd09f206a473d803281fb2d7440b89b110de21e407e8677211a37c46ed936e81fb02c400680d10b0601cc9b793c50ce6106c0818416813300bc5a58b4d1686258c107807383e2105a006c38101621b4c0178099115207440da81c9051607d40068551070e01cc10080fd13de346c87389d713aa27744818d17122e21f41238109066a064c1f083e90532362c1dd86af052503f6058878901a2160c17780bb001e088205dc56b092e07ea039c575040e40744eb89d513ba345c74d89a710fa091c671810b0212215c4618073041900360ea83b103ea0a2c01781b503a222a410380b1103a00041008083203a275c4ea89dd1a2e22c4496898710fa00340c980fd0cee0dac81e820d05e2063c22c845d07160a543a5874d101613b468d80bb1211003680e89dd10fa15d44ea89a713ae345c4818301204233444418d83015223bc747810910ae003436388c311b60bac0f18d7d0489026605880990462081458b8817136632445968335243a41bc57f4205985608c405880990f12509c51f87a90ce61d6c3ae8205243a381c18c8d010112142a102c7890eba160c17782a905c6081490e42758f1215fc6d585c8846302640eac0b10f1204e406886e7243a125c246919b064a26bc22b40098aee205c33b8717136626c403e892d10de34d46da883b2646002204ecc2b0aad026605880d1005e0264755809d144a2e3c5ca8ead16c62c5c5968817061226cc4d889bd0e2e02a44d38bc710fa091c6ce8ce30212218443188c711aa0bac3988244813b30ac2f59427005e3aac0ea82310e2e1eb43da87b7079e28545ad8b0f164a1a5c2ba881706820c2447589b3136226f418788c10306245c5e3887d18b6239c48782471b3a027402c81fd04e908c65c48b5d245e2c445938817061226cc4d8886f178e10d411841d592b6104204cc099018b03145ca4099816200bc20781d5013203f20ead2bd083e1c5c0ea441fa6b6310a0eacb8916ba48bc5c088171d7a0752207c09901a202c420b80fd0b06103c378802f079e44345878817136221bc80e8cf7083619cc081441789ee0bba208d10d16090f3e4ad87ad0f6a1edc75c8b5b161e4db490a8301102e0d044d989b1137a20f46488bc710fa235c7478d83110624241e740fd8b060c5c2038697033a03f460d93a328261e646368edd003e14341df440f816200bc5c48b4d16ba48bc9ae8b11102e26c44378d351072155c46e81d50f52160c0ce80fd0ce60c5c20383bf07b61e641388c350e1510362a585890bb510060f1808c85d70bac7a6818f25a50fae969845c879f07f412242439d1e308467941fb8a0214ca0c4c1fb048500263ee800903110f2e2a58bbc876b30ac6ae43958db2193c33b86088383120418380e509a220f40e08cf282730c5c20384010272115a1c2c3851b390da6072900086b340cc00a43538b1e0052171c78907560b8c2ac81730ba90d2e21d815686831a0408586d085c71e4417143318f120c442c182ef066e14048cd412d825a1f12177c58310610b6e321936a846308c416c427d8ab234da118cb271432105c588830922da269c054860a844f11f4072420f985641ca081cc5f105e05d408141f19a0e156418e858318be20bc0ba81e187ae4f042c590eb077d07564d8886f1b6a286457c8bc713662c4464683010686269c08480a91479034619c80d0833b067407e41a98ab207c20d3c90b0f52245c8c8418596461c7c567416184224872072c3050b0103860b08e568127107c7c2400980121194311406b8a0204f4028c3cb02f61f2a017c84f10b600ba026caef0cee2992017c02f0cca024c2c38d3b0bca2cd42dc804d175a0e54236801501ce0384124931b05b6014413b8227041d01460178093009a047433285e50b0e16e45d6846d01ce2cd41ca80151a760384124931b01ca3f84028404d812619942f28587005e51540498d3b005e17942c38b3500d619942dc8c7b18ae0134245801501ca119c0918063055612f4a6d8cf081cb0ed41554093805e199403580930bf201340728181016212642e09485030a11bc118947900d246742b58203034e4c6c1b493c0830b024c2fc84c50161039604986650bf200bc026881281270ce44548093005e072429881d10b2a0732049c06b067222a401786651a0e03942a8819303a2024c4ee887d1e4a0832049cd5d01061e240498df281cb1544211806b03260f8418181c90cca03942fe91330b7203ac7a7854d13de439c4ea835d122e1e4454740e5828601ac2a8842303260f8418181c903a207340c3838f01ca15f404089ef21ce224c4458d59094a2774362837910fa) (q (ReplayFast.packedGroup 6 0x4d0436d83430f261b6444e88ed106e07cc278409d80ba070401583a3013a04cc09388171c0a26cc1fe83ff18c2294487786490b12152c36c8bbd046204ea04ec009162a4dfc5638301044215cc2bb8589177a038a02ec1c1074600ac5798aed102e26cc630805d1fda027202ec00915fa04cc02e90ef15d6091e2c483ca8383070401542338e522cba0e0c69d0b2105363e38d0701824d7c119824d029904ee3948ab481c71ca459f409d8e522baa02ec72915e500ae004802b00ba073c0c981b5030e22a40e48c2903e90176004802b01c6070400480e300560e8c02e8a0d16f604ec5be405d9a9e0024071802b0746091c0938817136626c46308c91178e21e44e88f9d00ba034c04e830126821c3c36a9000813b205c4d98c6113a23244607940f0139017655c8ab126c20d0402e9214848f00245b08b15158e04143f58bc92695038e01580e307462abc57781a515ce04144838817094626c45e38d2f0e0e08d471d40e38012091c07181c194022d4c55b8b511686157458240e38746070413e8b7d171e3ab45648b170d82038a13ec13307463814093881707fa0ffc4d98c6114a2192436c827d02772af45ab8b0b0aea041409d427d84622b0455c945b156108c640b89b31922303c069907f10e6169423082308383002458a8b7b26fe2b1c95380e386020882015c0090056081c0e78143032606d40c388a903920fdc471838f01a61544071876500021f1c683820d06ca34242ac8905184e40da071c0d3071e0fdc5df89ff13920c141838d89120632fc63983f3007f192c268402ba7d2070413e80e3102e26cc6488c61181e00ac4e8803f16fa3ab4564809d87ee027201fc0e3102e26cc6078c910056085c4dd8c8913d222cc2c887c70e063c6c87984b7049a0e94073803f06de106c4b0402b801200ac5bd427d80121f1c0718817137632244f489bd10fa26cc63089b115fa2bcc57f8aed155e2bbc0d28acb0b2241e45e683c71a6a4d8411d870311a20ae478d84b712260e9412683df06964ca20e0c00901c6091c6d081c104e72d441fb82fa8383038c40b89b318c209cc00480e3102e26cc6308275137632244f489bd10fa26c443c886f1922303c5b08b8d26fe2b1c953944725ce34d449780d31f360fcc24381c1072a10ac679427580122dec139c133177d00ae0048ac7257e4b9c069802a848f00240718817137632244f489b110de26cc6308afd15e62bdc57f8aed155e2bbc0d29079078e091669a898e846308849cb8305060e1342110c0d30dc1083e2fc84e2840b152c7aa41fb895e17540bd801483e3337c1db41d58a9617642ea805f256d06ee7508ab080e70c0c33b8c0f1922245c4968e3f015201cc73f836b0d9e221437e88af09da1d1c43683c2834b2bb42ba8aee833b15dc70041638a46142a0b0c71d165d04e675985a482570c5c10c86528013213c0044033902e00cc4d84127888e27c2084cc77140903f614588388013216c00440db863a0a22068d2c716462bd445b88390582502a04ec0d322ee1afc618408396ae487c84640738aee190ca2b405b886a22da019c86f178e509c6238354803b131c5ab400d82f6163c2ea400981a2002400e81d1001a1a741d6400d803a09cc00480b101a20034041805a803b034400480730d3a007406d800900e6034418a803280e7007400480b101a201cc041809d01b752a4007927f0e2e3ada05acb4915ea3a8455f409d8162007419a807281071e242f68c0d097a0df43eb921d22f2103424b850b1d8501ce00e80090162034402d8eab1a724af441c89d71a2e51fc030cdb32389016e2f68c0d097a1c249518bf326be01b4043831b024e1e6c62f8dab03d60c9a00ec1d50012034400e831d00673f4c017c4bd19de4ea200ec381001a003c0068fdd001a4af400e83b1001200bc50c8b89169a4d745888b8115f21b1c41c830113ae27544ee8e1b120623bc4c3887d053215dc2c1858901b5003606880090bda02c41be9179092e0c948cd800c803b03440048407062e00347e9400f93ce2e1a006c4bd105a1ec2004c0d1016200340078009006608841068399003a061a019ce2f27be007634b87ff00ca23aa007c0090162003c3c48139078a38bc05a400f801a02c4068802f001e0184454400f8012003405880d1001e2e9c18e8377080e0d241a393df01d218bc114862b037600740ce400f863a0ddc3028e2f27be02742b5861a8013003405880d1005e002445481d1036a07242ba80730aa2108c019805b028e1ecc6ae89d713aa2774481887d001e0cd40c983e106060fa46c58e3f1d020a640b186ae801f1e242a8858305de02ec1ef800f02c2064a019c1d1075a22a42a8842303a2080480e89dd10fa27644cf89d7116236240418001039200bc0da8207099a088407e8697041a23ac17881830ff611641f18df10a6e00ca039c1d5001222a400680b101a200bc030c1d101060eb4000831d039201cc683908d0b3227644cf820d05e21fec2ad809d1cc2125c246919b01860f6ca0980611bf21ba204ec4070d2e4e8c4758171242e011c26e405b83e20692004c009018900ce28c805a801302c406880090066042404e81f1102e26c4437812b1cb619dc9c041f18f121b9c90e8497091a3b0c389850a813b18dc04e4109806602c40048789001a0344017858305de02ec1ef800f0212) (ReplayFast.packedGroup 6 0x73c103802b04f6087c2a881ef01b60724106821d0e5a07342fc86570cee095c000835d177e27244e18979120621bc49586e31a120e4c10542578bf21f1c78d80c1049a0f020f7c207039e22a40fa828b060207bc450800106ba23bc5df8d771bae15cc63085c50392179412b438d80ba0bfa0f7c207039e476431240db863a161c23c80db0576085c0f7435f90021af21acc00d00a20a341ac42958bca161c2af8589081a4a342ec829500bd087e18180050846248c4ea883b204620e44cc8a4713420b0410e821f06bd09e6002890b071a1bdc54d4009801209e211bc009046d0e0e0048382882f0024310403b801200ea064c0090191104e004896a88230024435440f80124a72204c00922d1101e00487ea86af00241ab433d80120cf21ffc0091acd0ff600484da87e7002495343e980123c3a1f1c0091c450f6e004944684df002413743d180124b0a1e7c009249d0f2e0048ebe878b00247e343c380122882059c00901650e8e0048b8c872b002458a41cf8012073a1c7c00915f90e2e0048ac686fb00245a8437980122e4a1b5c00917090d560048b9a85fb002459f42ab80122d82142c009082509d60048418848300243d2417f80122dea07dc00915c502360048b2a81071dfc3dd405d80ba0aac42a800900ba03ec5b98af316f600ac5be817f011a487c6c78b75026609d44e589c3131621bc3a480831ba61394298855f05f9023661680090e7203ec0bf8b5716f62df43f7805d16e62bcc506802b0b36205c02bcc6119662efc28f8005125a32444d889bd116621bc43c887d12c21f046da8bdd10961fc449e894112aa230c3c08057011a0a7c32681e3108e13ca0bfc00901f62dec9268b7d00ba2dcc5798a0d0b8605fc90f8d8f16ea04cc13a89cb1386273c4c5886f10fa1d245ee8dd3148e14f441e889709de185c07288c082ff30b400487390056161c07d87ef00ba2dcc5798b7b141a3184648800519662efc590851f23b60904585817f1526065414f89ea80d7174c3c2806a81f7017407d871110aa2e7207dc05d05561c4407d805d170e30b402e8af507ee2844015859b18c2001466d8f9d177e32cc5918b7f0eca1df431e82850a62219400681830f960b92142c05d15ea0fdc6308cdb16fe00145918bbf19221fbc015828516b216ac79886df04822a4c586428598c20fdc66d8817066a26c207dc00900ba03ea120c0090bca0c7459a8c570f9600548198439050a0f542d88d3d1c46067c13e850b04810d2e36c84e911ca1d3a168c817026f19dc4d989b118c221bc4699009104604dc168896e868f19dc6a142d585aa25c21a1c817024e22cc4b042eb9ebe04d214cc0090fd64ad202cc00914422cac961830307c206cc6ae8a4b1822059ca058a4708b60b044d088f505e6015c02c82991dc20a4202ec0b100ba027482a876502660c642c842cd86860b3417543438d3e2c0a19ac87910de15f433b908d059e21fc864812c864f26c42be867721e222420e2c87910de15f419381c513dd0cc6045889d222e271a107c56f041d0cae3a587491f5613bc01a8ff080b710bc21b805a864f21bc166889d21190c663e3830f8ade2ce2166c87910de15f44f7908d10fe407c166812c8277034c06b402b805602c201fc9791b121b8c01f85a2805704ec01582ff828e050c38a820c81ab0ffc32580d52025081631e86410b12081414a42fb87fe192c06a8f9480a305d46ff805085df08446b542958a9616242f6856f0d7a4f842ea413b8056460207dc711170900ae42a80fb005604ec0a182338862053209dc0fb028604ec0a642318e5a073209dc009027603ec0e488a9036a064c0a181cf0462083400481f51152073c103828b133908c613082950c8214ba09dc0fb0326128409d414d8462073209dc0fb06ba080400081b50326050c0e4820d115204ec4a889d5001208742ba81cf10fe434c5df89c9138625e44818f9f059e1b8c98b848106f104ee0048bd1039d03ee42a800901f62d445a98aed07222d1c500813b102e26cc4598005163608cc5a1814d055108ce5768391102e22cc4d88879046600245a88a01052a0aa634f8b0481f700ac07d84310b21088640b89b110f221bc43f823a81f7164404e805d01f60aa41778a0d16fa2b6458582211cc50bbe1c88127102e26cc4d888b318c23e741e882e385c60bae34f8b0685c74d8469a88e08553474413042958f8e0984149d2ad0e0509863e387031e3612dc12680e704c103ee02e839101f50a2640b812701ae26ca13ec5890a96177207dc09d00ba04cc82a409d801203ea02ecaf30e562b2a015c8550056017404e8fed04e707340a182318e5a083204ec00900ba061c0da8001013a07d40c981cf1152081c0698936838333f40be409d80ba061c0da819300560e3c34e819301a600240e784750cba0caa02ec00903820e8c02e809d14022d4c5a88b0503e7088440b413b801209ca04ec00900ba070404e8b7b157a36946bc40e38bb214240d4409d805602747f6805d0382038c0f9813a844322cc34f41f381a60e8c09388171366303c6308c91206e3e744e8907f0a96204c17f8d1d0daa08842bd8873110e1b6432485a881c700247f680e2813b002402e81c1074602745068b7b16ea2df455e8b0b0266034c40b8ff71c0a4cb44d989b107fa0ffc6308c91130e21bc5e38a511f72))) (q (q (ReplayFast.packedGroup 6 0x4942f285e3102e015426189b31922001455982ef180101d62a585f12546045c13e4055843a30b2024c02b009203441d88075039e081c0c988a9028e06d405a81c90aea0dfc0fa831d021a0804000800b0d8e2efc4e489cb13860a8c4c5886f060a25d46da87c110720154135841b051e0f541ee817504e9043618e878300a20c447f982bb002a3ebc9a983e50ab2003205ac075039e09ec0a388a90326034401585c30b12152c1e082010002002c3638bbf012e272c49189d51316291c41c88370e9210ac0ea409798c2261c41087490c7a18d203ac0d1009200ac3698075170e2d4c1aa8a2515fe0fdc04b8b631d5a0c8c40b8cc71c0a26cc4de863d0c96324443e80b5171e1b1c3ba83671eea485445388cf060a0c1c07284ad00fa241c0e1810d1ad61c7c11140b58eca1b4c3f7873906220cdc7f989eb0a02142400a828f21fa163c034841b1e2e06a204bcc2d0a9616241aa8aff18c232cc31e85d500a22e3c04b82050831025e6488aff162e0ff4180859d1ee901d6068804900ea27c4576838f15ea025c57781a5102e26cc4d889bd181e3184437887910fa4f8c43f8bdd04760a3c1fc83e51c0a1dd487e8af7083634bc028844706b1025e03a8af500922bb4068802b078244ac57b88170d8e170c1c789f1136626e44d88c61130e26044378bcd17ba20e441b8ccf085a225c38f853d0a821d243a88c8306ce07e45e94075809200ac0fd809700ea28441b58b7f16922d641fb8077a6c2205c70289b3136222cc3ba8c611a6a23444b0407580ea0f0c1be82ab07e60e8c40b8ebd0d8e26e44d89215200226044378305060e2f746da888100ee1c7c64188db031101d636987ef016a205c1fb89b3137226c44de88b3181e31846488987130221bc43e810913a22efc6598bdd148e1a7c28f811f0f724eac6e98367149215e43c987970e3e235c47288f9119201d40f18168823f2d6c4f581611a6a302c09884c8816b1fbc5008b431696205c1fb89b3136226f4630886f10fa2efc65993ab0f822f746da851f00ee219447c81910e3e05a204bc1fb009216242a5809714220dac5bf8b4907ee047c59b8817136622cc6638e05181e1a7c3258367161a4a3455f80b5044e114208fc81706d628444d988b318c21a7c65982051619025e04b80db8e3e03ea04bc1fb01a20ec4024802b0da61fbc04b88170a9616242e189b3137226c44dd88b301b631846488987130221bc644928d13a227a46638bbf17ba258431e86490bb213940b086c70f724eac6e98a490ea221dc08f4161958227ac14f8d6a81b726cc63089d1137a21f44d8886f137226044c38c91116653041fb8bbf17ba291c46589df112e036c41a853d0a821b1c9d58a49023e1d4204bd48b16960fdc0b085890ade17b404b84290cba2c1204bc195012d07ee068802b0f0601441888ff3002a07ec508836b102e331c459863d12c2003420d8447a6a615620fdc02b01a20f04024826f0da61ce43c184471fe607ec40b44478fde28045a18057102d07ee3c18311002a163c02889b31166303c630810912c232cc20d863d26a615640fd43c18f0601442c4854b0baa0edc31e858507ca1424172827f064a1ea422b83dd07be106c04b826e81a3034414dc35511520a5657f82798b5a2cb2068c04901a2064c0a381b5020615420eac53d112d040e0e7800513aa248c1f68303040e035447184231aba291c22d8c110f861322068c0d100921fbc0db838f06fa02341e8881707c2040a0dbd329036e27c45768af515d22bbc0d28423102e01ec70289b1137a21bc43e92f521fa08820dbc5ad2652488c59189f9163a2c6c9b0881701923af470289b3136226f4459864b11c20a7c14d8c9110de21f46058d6b036e2f7426440d184de034413b826f01a2068e2d6946281a303442304195925218f477b40d1a652152c2c485c301a206540c2800503aa248c4ea8b7f15b64b1c86981a2832b26cc002818481a34ca42a5858900921fbc39c8195030a001449189d503aa291c06841d584f21c7c566928d19762ab20d1ca4713bd06564d988b318c2324410e800526560ee4102869f160104463c18f7f1e3d012601585e70092073c0c988a9028e073413d8111034607540e482010002002c25588231392270c4e7890312fe21bc43e8c830e42291c41c87c1057a411c2148bde8223073c0158193040e15441818423000a26644ea82111aba044400540498056179c943802b0bce012422e819504ef0ebc57a419583aa179c40b89bb191226cc630855f0a62166c13b89e9270e2cdc5bf8abf15b64eac6598bbf0a3e21940ca85cc80af015c4d9427795064b2a0eac55f0a6200343c187cb075630f20d1c55f0bce14c414a85e51ef216240ea844703464a1413b41d58abe0a542f2858903a9012601585e70092205c4d989b1137a318448b886f10fa0f044f8838f15d22bbc994932b104636d421187f70a3e01ec148c29108b10f061e0845d86d61c7417e40498abe00ac298858900923aac22e846195ea1c7c565445d868609ba0d1c79f0346200a223c55f0bca162429892cb03a9106638e8b40878326cc0029462872727c406b8aec871b292487a86d884af05ec498801f0a49087e14b89af022108761be80051635082e6078641197e035a0f7c23d0c49036e57b936d12c100ae42a838d0fde017445481930286) (ReplayFast.packedGroup 6 0x1c7c569413b94020aa2081ca0500aa2d0a03bca111692082c5ac4059838a4eac1c64055981e04ec81b4011809200ac3f780550022073c10381931152051c2a88303000a0fb4485892313aa040c6ae8423133206d43e1845913de0a742f383f1039223d42f282f302d20a9a008c05901b601dc024932902f22bd41d78423005615bc2f38aed0c8240e487f89cf0f5244ac43e8783002211620bcc5ad00ed05a60438693166a04940d04077809201dca314055809200ac02a81cf040e064c45481470aa20c0c00283ed1246275414281030846292c0458d5d036a27bc499899923d6116414e800b0392031c108818d05ce268436c878308420adc322826b1a7d04360da81cf1af6061a02ac10d08ba015431e8cc32655059e3338c0282233af42568682821b043406dc0db06d5043602484610b5a01da085c1bb160901de01585e70151015602a827700aa11740d1805580561b4c3f785e700aa042c57f838f15d24ca403b410b80aa00ac2f38049014e06dc15583d122d5029e13c835480ab00ac2f3856f009217b402a8aff071e2ba457693290c82108c84d81690d45015601585ed0bce012402a80a70193096c1aa40a78056179c05485ad014d02a60468b1b0c82032202ac00f005617b4024818500aa029e18185e70ade0dac1e8837d07c215dc053940b08b60b9c0ee86bd0ce639241d187830f961ab2053c925124223bc43786f31ab901560158185000a275499085ed0ade1af40f5879f07de4a149c98068809300ac0248055039e081c0c988a9014e02d405481110392061c043858f02f615740fa831d021a0aec12b8faf02ce0f940b040a7809201540e781930aa2001445480a7030e042c0c4802b02f2021c4ea8303040e108c6ae89990f5208447e487028313073c0c98551000a242c10381890bca238c0da41898a962cd413e8a7503e9029e02a802b0092064c08581b1039e154400289d512460c0c454813100ea029c0e481b50aea0bec2119023149606446ae4179839e15440028923115215bc0bc863d07ca0d5c21190230f520b9c8ac417981ee06d412388a9039e06242908186821701540e781930aa200144ea892307da0c0c45482070056012408581790c7a157c0da835701aa108c52390231496238c0c8d1eb1342440a0bcc049235601540e78193000a242c4548179030e06440fa90f3002a073c0c98005121600ac2b48c3b0b16072498e81f50e0a3d7c381824d077e13040b982ad045a300a0bcc055009246ac0e78193000a242c454802b026201d4053816702f2005487981f50323252454d4179836a07242ba81cf000a25440e688a9203e2754491828d040200042118d5d23d647f43df8178821746ac0e78551000a2754491890b07da22a437886d30fde30340e491bd03ea10bc7258a9b0216509c11b8c11057a04b20c4c56f039e00144ea89231152181c2118a4b23d605a63398ef680ab00ac0248055016a02a4088858f02f605a40b3800d076e157c0d2416982f6163c043802b016a15bc07b88171366303c63081610c7a15842c283e507b620943cf83df189a15641db804706321374286416182f6163c00683bf08ee4e4c08f894c822302a405a91ab0222059c0b0855f0b0a0f943cf8191038600520b3c5590a6232940b34161822246ac05a8161002a087c0ca85d50bb205d497741618ad2162c0b085d51a9605d41568068822346ac2b781350312044209acc4b036504462b791ab008e13749c9821f055a01a40ba813502221752054c0b5014e02a4042858f02f605a40b3800d076e06962c2833282d307a40bd858f010e15bc3038a130c061af4192879f0ac20f947d7843b02d2293428683b7250a1562054c0a7235602a40c88015036606942c283e50f3e070e17a852c836733f42ac41a5a356005405a8161032b0bac3cf8d0b0d59064605a80890ad2162c0b3816103130ab41f24169855e0a920b3c5590042093472a41618baa17640ba8332815315bc3038a13015104462c5850c8153312c05440b58b12152c61d8593015205ec00685250b0a1f1c3c182e481530524328405580aa016614a835480ab012401586d30fde01544f8838f15d20164994842300ee166c40b8e05136626f403d8c6110fa4cac87e851f10c901de2118aef071e27c45769361102e38144d989b1137a01ec6078c6110fa01dc87e89ea80ef21e4437838f05f22bbc4f88aed034a4d8469a93e310fe08ec4348e8680b30e3c57485c300ea2abc40b89b1137a21bc5e3887d00b229b40d8932927b2108c22c82c113bd0166574907515ce10bc21a863e80ab0124378802b0fde015403b83c3055602341e8805907c206cc5258d5d1b6a0c0c60881672816116c17489a1111a22dc46180b50716205c4d98c910152362c7b7893a816b0aac09880a703c6090c1be407780aa01240159329016a01dc40b8e05136626c4459876518c23244002886f10f24cac1dc8b1d16322acc4b086e91b6a10ac1088dfb065e14a4406901f0fe101de994802b01ee205c4d98c91000a0dcc1308076816b02d40538817136600140888076814f352c298855f0bfa029c2dd86e9259603ac54c40b581ee02d408fc783063103462c79104816b16b403bc9f916362c7403b8b2480ab01243f7824700aa016439a82fc80ab012401580551d560d0a02ac0750a9616241238a6d166a)) (q (ReplayFast.packedGroup 6 0x2ae45a180a78c823bf2048c00900be0154024813100ca01de1aa88a923ae2bfa032c065039e064c13d81b50392146c48d89c90f5222c414940658de21fbc77d89b3136221bc43c806500e70aac8468ddb1be101961c9886f192231841fb8103177e234c4658677066a1824524404da35646f2008c05f00aa01243f780730022275c45988170121004614d804d00ee0044032407380aa017c14d80090092029c0548073009901de1e889ef055501ce01587ef043e25b41268e6108f601cc2a88371149501ce0ce8077102e0f0c04682ab06fa0e8c07d80731365029e024805500be0024054802b0c0e15bc50980e72726204c2cc80b9017e030c730849103d22f2c0aa84d70e121c0c1b087a903b619cc5328837014e22a2054c9d713aa22cc630807d0c1e3bec0e7407d843a2bb2032c0650aa101de0088aed15de190454f40658326061c6bd81b480bf015401580090de201243f780f700ca07dc02f8077030601f203bc0771152021e5a0873515c901f607b879f1a8e04ba02fc0f7005a017a03bc12700ee073c0c98187039215740fa4077824e4d2c4d989b1116631844378bc7037a0a6416693ab06620e3202fc07703d2017a03bcd4b235617f46b081eb0f3e01a494282ad03021acc96540658056015c0044063a10e42345e18b1c80bf021407b802d00be44fc4b6405f8bfa300c02f81d70899015e07b8a8d1e223fac40940558056002402b80770d2601f40318c99042e0c9404384e700aa049c0fa828b00ca073a02ac02b0012012402b807700fa018c10b869319320c9404384e7010202143f78817136626c44dd88b310de32244f4805501521ea4382913f180101561aa805516a502a641c840700aa04ea043c43b20f901964548187036a0c04480406380560024024805700ee01f43498081019202440548817136626c464c8217192221bc03280630eca118c1c7837d07160c0ca5d40658e0a1ea4a13812514d1018e40b89b1178e085c11a8dc100c641d404384e680c701b4092824d01ce0dbc7c480f900ca018c24e8aaa8123064c0868550810f0fa408540818ade17b425e91c280fb1a4c04284310be207a408d81990bc20244016820302a61c1415f81ab06bd01de61d91ab002a203c67e8c0d28f6342c01580770f2a127473040778cc200aa02bc5870bca45e402b86930bba072c090933500bf1ba40b3880280af30ec67e93a9187633f48d585e522f2161c05b80bd08423de42ee86a7055900462d6881713f202b458d4009809200ac0088009039e064c454814704f6015c3c1805f039219dc2be8077036a190448d851b0f52270c3ad892b23c101de10381cf032622a40e4857d06fe07d433b878304f60ec42f381cd095601dc03e81871bc23af40408951116210ac648892d13ae45dc84686230f523c2203ec43b010e0c740e7827b0bfa07a408c91e901d60ffc0e9804f09f61ea4034833d0be618f4225850a80ef07242f381cd095615f433b87831fe60ec40c887cb002a45341b2875b0a6a060427285050a9e027c1298de101021f0c4a8892d0c45017e3c18ff3028e081c0e7891500ee06d42bb851b06fe27240fa8d8900fa017c0b485f1206e034c0c3405f9fe61f2c00a83650eb60b1c02f8505294d01f63c18f1f2726341c246935f058e142c85f4077840e073c2c38d0703ea07bc1064057828e081c0e782010002002c3638bbf1396270c4c5886f12ea12143a4808b1ba6004c16284ef0c2220f40728984804b1fcc41b4009809200ac36987ef001201f422e827700ae205c66389b30c8201dc0128b5280af4a1c3f783f700ae28445ac8b37102e331c70289b10c8e0cd40e28a4880af166c36987ef004b205c4d889bb116603c44378c89004a2f7437f80570e3a2cc2078c3f7136626c44de8c61192221bc43e88d319662efc465808b17ba0fc432288c308021b6203ec009009200ac36984cd0bce06740788aff071e2bd45768aef0c8219dc9b0916b153e01f4215842d022103c62f380f123ae0d52078c5e7033a03c41e1836b05560df433b916b1d7a105c514842b085a12b437c8369107903c62f380f123a2179c36987ef1686280440b890d0f72015a056c05513650026007800904ee02b4024818d023902b60048277015a17942c38b350056170c0c68a1106d64d6c5868301126e2664063821102ce1b5a0c6d3870013012401585e70012047457a400984de00ac0568085002201240c6800909ce085c0ca41a38a3a0fe44f5418d8056179c05680110092002410b818d010a0656092843b1ae900262f685e70ade1a4c0f4811b1fea1af42f08009082606540dc84d7135e1baa0cacbf527f6054a056c0ad170e10641aa8aff009200ac2f391d6815b02b40ca81a1966e1cd456d4195815a4e1a0c8c7cb0181062640b88b3114102b623085ed0056179c2b78011009202b408e8217008e138425c84b5002a0624137802b0bce06360c686410aee3bf438f8aac831b280440c418997462eda08ec36b01e347445a440ad8bda00ac2f3801100920624508836b16922b6c32085770a3626544e18b0d12560c7408e831b002a10e405680f106ea39b425a82e104920b4c33986ad0c3e1e7c0ae80dc831309bc01580490bda179c00881790aee1c7c4f6851b06fe270c566886f063a047418d8015087202b41ba8e6d05c219cc4d5828282f3) (ReplayFast.packedGroup 6 0x8a417b82d302460ea200dc0db0166003c00d804900aa2c8c1f380591692190466240598bce01da02ac01b00aa061440b8423136626c44de806d18c221bc43e8ff918de3d04009807d25ea43f428f8bd480ab1fbc00d80490da61ce402a8185102e108c1f389b3137a01b4630887d20723fe46378a0100f50156024878307664e1a00dc0b3001e006c02a80a716462d2458680bb16fe01645ac841f17524d841a087bd0f7e01b417c8d6e80b3029c02a85c300b230fa053c0551d56029c05dc05500920824054c0050f060eaca0e88131c7a1562053cc3f10de2f1ca1380130dee4f741c28b0e80ab006c0538a1116464b1c5a483e701262d6440b93610fee26cc4d889bd00da245c437887d00aa0a42053d3870e3e01240188acf26e20ed2018c0050ade1e0c0548f1f07a61ba4246806904524ff42ac82c30962005416b80308037012400d80768127152c02b4091a4ce0012041c109140101de9c381a080af34dc002404980ae012403b8b730e2e205c9648a0d164226cc4d889bd00da3184437887d25323fe4009807ba1fa147c4f540778e22284459192c707ce205c3fb8e05136226f4036808310de21f4446845880db108c03d405d800a17e44f2405996462c34217830910de2f1c1cb8435182210dc44b405786d61c440bf40498c622e1a014c54503d9002619480058052064c2508009005207440e7827b0326081c06288a9004601240fa8301000a0ec402b81b50aee40e432080d51392270c4e792df116a345c495887d01a6033402c81c920420834178845f03c6230c463885118f2033a02cc02900ae06d40c98009009207d40e780c51152008c32092df01a6061c063827b2072273c43e81d101ca01bc2f8820d03ee00b4178909f02b5015e0728059005200240a24005805215440c981cf000a248c00481d1009207d420e8e4f0419012601480c51152008c00481d1039e09ec0c9820701ca01640248551060600144918e2b012607242be8057036a40e432080d50c5a270c0538f3b184624ac06680e1041a0bc4109845f03c6230c3f888570cea13ac30e405780ae0392024c04901c9016600480b0805300a4004933c80930c7403b402980520024015c3790e6203ea014c391001200ac07c804900520164398805d185a008c630851b15a501761fb8b5316c62c5c40b8323242a0c0470289b301aa32442478a9280b303240ac4029872230b402480f9017631841c8802b192200a48048817136222cc171813a809303e4024805900ba1cbc5a08b2f23a2008a02ec02b0722017440b80e5097a1c244d98c61177e1d940368c4480b30124015839100b20124072802b0722303425e87a90e1208d43988acd0602253a024c0f900560e440048b4d162201241808b951af20a2401140598e5e2c0c4fe81f2809320cc0158391001228649ae818880570394048804900b200ac18e91d700ef10f401d87d501d50166004809100ee012406483f707221cc440b83d913da04da024c09101ca0fdc1c8805d0012016405e831d009238143b2926d1a0e34f40c08287217e43ac22b83e30a1502f605e8059072201dc616839100ba039407b83f718c200144e29355165a1d941908b2480b30e4402e80e501ee01dc04883f700b21cbc59889fd05a1016603b809107220394378800914322d7459d8817198e26cc4d8864718c2016419a402b87220fdc04880f9005501de08180f901220e4407280090e620ce4569861300ee2ab2081c0f90122002406440bd818a0e4402e8009017a2e52062c009106602ca048c009004603141c880f90122205c45989b101761cc40818ad513da0c8c69a860d11c1040e04880f901761cc456940bb87ee0e440048a19169a2d7440b8323198e38144d989b1137a22cc3258c9110de34d443e88a1148e238421580ba8123008c2a580910e62341c5728009288502462a58d070722024207cc39100ba039400480f7067103c601180b281cb039407891c50e2e03c60048db081d726ac0a740e78c8a191c36c88af260503960a3800904c503268e88b4c817b0244024c31d007610f40118d3d1a0e06045fb8dd126a61f6c1f1819f0a16012205dcc0b053e1fc46b59102816f130408a40078e7219042bb86f1004a20dc3bc877b13ae27543c9879711de24b412f88b9119a187491c84690362001c45e40ad8ac21e2c2808311066d02a62b0878b0175029e1818a0e812300242d68b2680fb10cc836406f80de303425e85f519521f7c3508a948053009c0148baf13e901de2bb80a680bf0034146801480ab1a04219883a809317cc03440458c8243e4410400980121524717800880631e0c3e5880680132154004402b985a318481c807c80231e7c70480688013012402f801100120d544548aff16a62c5c631851a8013004402f8055009200240e78193036a07241458ee68013004402f805500121bc4024802b0da6019401880450c8202a46638d2f22d50196155840722d5011609886f100561b4c3f78289006306745768b4314022c1409d83010cee189445d8429120623740fe8e512245004602f805500120124015801107620c7404880a9042e011c0568077033a019401881cf0326073410681b5078e011428d86410c5a0fd44e183070a7100c677d916b1362106c43c8030815b0c74302856f009a137421d8f2a815306740e482ab15de)))) (q (q (ReplayFast.packedGroup 6 0x14440318005002e02349ef831506ee460403b871f1d4a46bc2b7860727262b3c034826901d207ac0d680d90d7a04543398dcf0eca429a072c6730c0502361cd8ada810b0e6c569406d800a0c540768a2724c217f454e89d3079e0ac42048203237201a4036853103d615bc1b686bd010a369a031c39b01f500ce2c583528037159c3e48806802f006c00b8cb6803702cc00d8017005f0bf439a80fa8037001400d801706aa02341e8803322d60aac25e8c0d0e121ea411a8d5d13ae345c1e58315005d00ce00b808d00360d5403180e5072a0c241e8803281cb03e49c980690212013440b89b110de034c6ae827119b1035621880808113161c2124063802e027200ec6d910d2185200bc017003a0ce200bc8550166005c03188171366318404480cd81ca2082044c0050036033400b80cf00c6205c45987650dce11ec044810d020615cc0ce946b10250226002801d019a018c00b90cb062a015c9d4857301a9018e03188171366318400e8ff916321cd4567405b800a432c02d4063800a033400e80170036432c0678765102e26cc4d8891710de2f1c02d8eab00c628945968b8f16a62c5c17c83e70ee60c2467383bd011231847b040898f2e2292031c6e710721ea48a78705079242c4128405b8ab2015a00bc0b3000a033407c8d4b00d203bc00b8cc3000a208c8a683df038e060469b85bf069e0e9a00bc005019a352c07c806901de060c09387ef0eca1ba46a38229283a06049d48d371d56205c4d989b11376245c4378bc710f232248dc83a708a6016c4f4808907be018c3ba801718c20e32093c0b3000a14c400d80cd003a03e40678d4b00d203bc2da85bf0926205c4d98c61024a08a40e386e907be150a092c005283a05cca2e894d077e154c68781d7244d0486002854b0b1218eca178121283a178c28481f0824715d41104121800a152ca1785f108190476597873515a501563b2805482230c9c5a1410d8a3e190440f8b4b16a6280458d92cd160a1dd4184815e8113022459640cf81f246dc14b405b90f22f1c437801b0de20cd4044805b160d033600e859080b70c2402d401d8036007406780f7019a008c085881713663184992864116962c6c91d8b4c8217001401187d507a6381c38287031a0612ec25b863281ab205c08189b110de0352084c00500ae156412682290e0a384423540cf803a02c2066c01d016503164158b2681132acc58083471639007642a856f003603140448765003a011c10c88171c0a26cc1ef80cd021600143cf84dd0071033604487650036007440b89b1178e031470283e91d563fb48ec8e2c803b02243b2801b019a10c400e8817136626c4630886f01aa208200ec0050ade0314066801b12e602242188607003a1d94067879f142607ac07485851c0a0f7c0d781c702e500763b28eab0f060424064801d104104260028dff01d21e0c3b284490036180c2c7858b100a4b5411790428113001400d8973019a031418c80890432205c4d989b110de042408586e71d4a11ec9d4819d01aa040a085cc610266237a084c00500360334044881713622f1c43780c50432011c18c856f048e033c229939301f213747528a3f00d20f940b98673129a0efa044c01b063203342188089019e03e68d7800481130014303801b08620c64066856f019e4e4c37386e9142601a423d822901f20674044863d0207205c4d98c0f18c216849ff4089800a07ac06f86bd010a0bdc40391ab022605ac0aa833f035d021604480850bdd03e6301858f0b1646ac4218014803b270c1e6886f13de0072067c1331c0a368c067938281cb19049f740cd800a03142b7801b01ee17e496e941d019a03941e280f9008e086410784950d16090207cc00501d60acc15a832c81d700148a6833b00d10396002801b018a033407b81330ade17e496e941d1d5602f4023820f102616cc7ff85fe817b00142b785f925ba507407b80e1100e1ea48d581e901d6039431e80bc81cb00142fc805d0d7a089433980e5065903ae00281e90bf2453419d86bd00d219cc0e98a6301cb0f7c6eb83cc81c30014076856f0bf24b74a0e949b229a0bdc652805c819b033418c87c70ade17e496e87851e36312c285919e819b00142fc853124c637fc18c40c5800a15bc00d869d014e03140238817136626c46078c6110de033429391af272613740268c4b00d2143404282f701a6067406a88210eca1b9c403847b0f5216849ed8b5281ab19045a98b1b28822d0a069c3e50b1e05ba066c01b014e205c4d98c610d3a03340998e051b463734067c8171366303c04189b118c23fe44378b1b163a2c846da90790489033605387c704c203244108765061d032632093e8818b001400d83150ade181c1d0804d0c0a02140f492c50232106c6d381550d7a037c31e84b714263a1438181330f5202f69dc83cc814f001418a85f9014e011c1078267017616bc40940bb800a17e418a856f00ba093467e908312ba1af45458ca080ff00142b785f925ba0c5478d804d049a01740c0807f096245346ff949b1499029e00280f7062a03b41d0860513a501f6607808301ae2d3203dc1791691006e7ee801b1b6101b600285fd01da289c98c85c1079e11c424f403d800a126407686011e6e17040c08a79007a071a02ac577223d006e42a801a8093001418a856f1e3e0f4c3748807091a) (q (ReplayFast.packedGroup 6 0x5c0c4807303430434536843b0bad05160d0814516950686198838d149241da0cfc86f17122d2c587936d1996259c16c419b8f5208d47124101805a2ae458381010852277a0cac02d15822d6c587936d020a040441c8e3b059622da0c4c10d00ae1564030824d02de33bc601806b0e0a02dc65683d682c700b400b810d1a9603e410c812f00d203bc08741378f8e149c78f83c90e05019e016801702c605cc10c813700ce156405683e5025e01a40ba806e82e7015c2ac824d02b1058e0958016828b190481c90ef03463d2a081c12f021a045c1ea817527cd04060168017021a077c213810108b60f7c063819e81f740e41ef8dd9033d03d62c385e502e603ea033c067010a049a00fc0931a0e4d7c163801f034a058c85f40f1828a16fa070c57705b5037e2158e8680a30384084810d00a203d4070407d821a0782037c10d282600cc2ea405d8f8e03048a685f900ba099c253403d807a005a035c17b22fe52549b384b702f900f6086853100d60144097816b08aa0682016c02d005600b4098806f01e200f406f81030d3226cc630807d10421cc48ab4103836e00b400b810d008202c40cd8195031206b429586e5067203fc8de8103195a105206fc03d01e201bc0168131002e1d940cd81b307021b9c374869906720f6423d8497091a021403089b3025e037c034807d03d605c439881af17fe2b4a0cdc02d002e02c40cd86e7092e0ce201ec02d016200f419c406f805a06dc19c806f016506de0168fd2836700b405840f1805a03c20a2c5d30b6a05140428068835b10ec0b4412b821a14c4409402d90aa00b2002c12b000906ae3178004834b422400241a18aca00120cfc6790009067616f80048337186c00241998a8e00120cad03f0009064e5b7800483232914002418d838e00120c4d029000900e601c8004830b0f4c002417f92e6001206fc0df000905e6a0e800482ef16340024173a4c600120b7d0cb000905ae9c8800482d34b140024167a93600120afd1750009056e265800482b349ac0024155a74600120a9d37d0009053e94f800482934c640024145a52a001209ec23f000904ee9008004826f2a5c002412fa1760012093d0bd0009046e75280048013002444c411980120c4a08bcc7d000903be077800481db03b40024113869a0012087c3490009043618b80048213100c00240b7880a0012045c34500090216115800480c70894002406184520012020c3a1000900b6002801700c2010403183550212022c04280e900ca10c401690cb016d04260028061002e02f406491af0211022e06d80418082022c0434109a1960062045c0050082005c030802d0fde04c403b80f9010a03a45d290cb016e205c4d989b1181e21bc041810d0033022c1f285590dce006412c85fa816f001418b8c3b0be2043c0cc935f016e4a8406f87d11a16066c3cf866081d3001404291af062e03b46a590bb074d021600283170742186c81f8795010a1952045c0050f061e7c202817501d2071c7d4404180c2005c303856f0082003c00b80610c0e15bc0208109018a00f436987ef0115010600280c501f2284c9c990bb00d203a40e3817100821c143e393a281172e94098807b0226022c40b40dd800a031418b83d304aa028c9c98dcf24d61f2c034816d01b9028e00287831fe60f4c9d2408b801219042bb8017076226cc4d888b3181e3184496886f091243bc81c8bcd01160a84051411388524d6c38f8acc821b035c582853b1685028e608898f13d614fc28e85170b4e402c0518e4c8213005c03080c981f20324070c3e5003103260029393235e42ec034817501d2071c9d140c5800a4e4c30d4061813a01842c840bd800a157c298931880c3018406280bd174a4604064805f198102f68c0800501da03142b78607002e0c5c07092dd021245343319175252a0c644038225026646ac35a86a9017a05dc089841b03b5042600280ed062e0cec85d929508aa1ec2075c00524c2289c158840501d5018606283cd174a205c4d98c61002e01848c08431021220845288765063104265d288171366303c04189b110de318400b863d003204cc70293e9021203364378ba50e562b3456e8ad520f20332084cb0b16ae2dd41fc80cd8682091200cc005062e0062062c017011a460202fc765063204ca00cc0510032017a046c005009a021621d92c480c3001407685310c0250642de85b50ba6122c0349295044a05f4265405f8ab204f402f850114b900660028051050e4bdc85d878508e5005e00b93df001200140468023002e0ddc0868ba500c60c5408b80850c82042428180c500c2006406683e7139220a46c480c706920f3c19c810b1e9611ec2084117800a005c5d28a9d021904564a589c8821b02c42c88005002e02345d2831506ee46040268c4b088a1052084c855011b023405941038ac612ec24b80fe81f7161c56b408d802e02345d240d9800a037c0898154816f046c08b94d4811b0014046801706ee0c549ef80fb01f23a94081802d016e10540a4836303d2079406c879f00d2247c06f40b7800a3a9418a87cf246a1c0c05b836e82070014752856f0c0e013450981e90232037c0aa40fb802e02349ef80630a221644002831506ee15bc3038c4b009a181420a81e90232076420d81550d7a037c31e84b70e063a143d4840f2771023600b8ba5002e) (ReplayFast.packedGroup 6 0x9ac021401f801e050c106800b014e08c2009c855001e005c00d81431152083405e80130762007c0fa828b070200940e4853b13ae275468b8c61130e437483c804b11da00ac100800106ba294487386470c8a0c343a186d906960cac038889c8057004c05e800b0f8e00ba012c00f041a050c00580890461007e00780eb0461004e0078017003617f405e88a9028615441f38423002607d41c38381003e072433b90e70a76426c85386c10d861b144ea877f122e039a00fc0170846161c0cc84bf18a1004e0058041033a01b2005c855001e005c0a388a9007a004c0158031036a002c0e486770092003c1068239002e006c39c86770c8215dc36987ef0ade4e4c0c280a300d21ea40c1891b211a00941fc89d513d624b428b861c8017003c00b8013006206d4320802b076222a40a3801f0402000400586c7004a43bc9dc84430cfa19ec4e489cb08360a2c214842b1b12262c0bb87d90e96061c0ff8119019640da00fc00f028e083411c803d00561e0c00f856f2726373c0c280dd025e01a410c80388093000400580248063003c055803c8057003c00b8013007a22a40a3855100aa06d43208357005631bc84d87a90f06272433b820d1a2e072415380490471004e00788a9028e004c0e4803100b206d42ba805104020004005806500ba079a032c00f002e006c36381b5021a0ec445481f5051603f49dc8e3713aa1924325830b18c2261c411874b07be0fe413586d90966113a02ec00f002e00f4009803100b2014410080011152002c0a386c7018a0174031841b087220e47b193b900662754272863d012e0efc2ac817500c2300a031c12f022e05d4079815300d101762b787950ac2125c6e781a501fe293c0d44059801e00c401e8147041a08e424c809101e100c6007803d1152051c2a8802b041a01643d48d5d13ae345c1538031047101660078551005602a401e4055801e154401e81470056003c3c183b303cd004e00788a9028e015402882010d8e1974145801280ab003c2a8802b002e003c454855108460f9c01e81470f06024c10681f507020e1c153823d034e386a01ec00f05fd00be01780c1229900be2fe80ed029217040c08287073e129c93780eb1db900b600b801b0c92192c37e4013801e005c0a385890a96014410080010016004c04b89d48057003c00b88a90002002c884401b801e081a00bc1cf001f006c0158855005a006c1c5839d001e0d5402a8017005e205c4d8886f10f201cc0408064805f006c00780f7005d005e016800f00aa006c1aa838b073a005c086863b055601641ca840702c604141f9803d102d016600780170cae062202ac01b013900f64d8886f178e21e441c819b1c75009e3d48968803700b400d805927be205c4d98c0f18c200f40118026807b190402a8820804f00b49ef800f003600f440b89bb191227a44d8887910de26cc63088b300b2009c00b810d0c7601741ec8d3500ce15d443f8063033e00144c783df1eb1018e00d803d001e019c00b8339021a015c2ac80610131017601e8a23063d016601e802700f100f642a805900ba00b401e8389002e043440b89b3181e318407d8059010e00b401e838900ba003c3f780e1102e26ec64489e9137a21f44d88bc710de26cc63080270de2005c086863b000a0f7c0ca8bcd1046037c3ba812302010176013811c80b3006c00780f9272601a400b812f007a00b410c8dcb007100f600d800f01f21fbc013802d0de2005c09b818927be00ec40b89b3181e318401e80870342016441087650dce120c23d81b11e96044202cc02d27be006c40b89bb191227a44d8886f1366318460780270da6191c0a2403d8036003c0138017026e03e40869393009a04bc034843b02da052c0308cef032632840a784d30aa9009e00b810d001e006c07b83391a9604bc048818d2515006e05888550b2202c4007802d079a006c099802727d24f7c702881714aa0f7c4d989b10c7a065c3208247181e31844378083007a03341fc8b5716ea037c091403d801e005c01e807d02f6013201ec00f002e1564006804c804f1644058802d008e003c00b810d004e08642fc856f041e4b7424a812f024e043c07785b30136018c0574027805a4f7c00d85910162011c00785f904ce02ec31e8a5480370b24058802d00364fa49ef80e0803702c42c8800f005a011c00b805d007900466da889c801f003c42a8fd2801f036c7e9805923021b4c01687ef27be01dc03d80110aee190400d800f102e32d466289b31362009c1fd8c0f18c221bc0a2401b805a005c0c287832726373c7f986e905ee04bc0348061003605c401c8015022e10ec10c401180b200b49ef801100de005c03d80772302043440b89b3181e3184412882107be1d946e78085005a005c08680c701e616a40d58eb280df014400b4011802e01ec03b802d27be4604086863d00a2205c4d98c0f00de0044089818d035605d40be879f1b9d00460168047002e04bc008879517ea01846e786ab035101be016801700a2043406380f3011601bc0d585730271022e0458011802e042405b8010810b0634089817d010a055202ccfd300b24602078c53101e10246077879f012103860168817137632244f489b318c2303c00b873900a2190406b8f4b207243bc070851d0dba0a844f5413f8faa04344d5813e810302041c1407386aa))) (q (q (ReplayFast.packedGroup 6 0x72002c00f002e004c0da8009039215d4001800b01f200340b7801f03ea0094000802900320e040c38105000a009c6e34029801e005c01280010402007c1458013036a00240e48575115215441c383e71ff244244e489c311de308c3a283ba804b002c0128002803f004c006805b0005003600b800f0006002c07c83e5002606d400481c90aea4e4c034800d03ea0e0400f8187020a0084000802710463fe41ef855102ea018c0b081551dba0642010c003023e002a00fc017001e000c00580f9272601a42b788a90c0e032430185510ce6429c3b28319000100360078003001603e49c980691152004c09b804d18960004069802104e23634023906a8013003c00b88a90016000c00981b5001205bc9af800d0516007c2bb864119ba20e43d4870328f604ea00fc00f03ea170c005800300ea02d40908a2b0aa2000400f400d8026000c004816f26be015a004c0d50015000e42a800f002e006c00681f50006004c0da87ef11520a2c00481c90a7644844ea810501ad002600b800f001a0a2c4548013036a000c320800b005220849dc89c90f5230346c480088053005c007801b0016003414588a903ea004c0da80030c82050c37887ef0eca1a343b7877f0efa1f1c7f6801100a619ec33e8f4b128e36244378bc71256272441c8c6f104a2f34096855107be1b6415c8365009e21443ad935f022e139476e812905ba28ac6fa4011801e005c0da88dd04be2752006c017001e004c001800d0022014c0da8641022a2082008c00d0006004400ec017001e072400981b50c8220844e48d89116233e423d856f10aa03fc95688a880231a74005400d802e003c005820d00be12a2004c0531e95000e0078143029a003c00d8029039200340c3800303ea04145158023051622a4009800b036a15d41e38143001200742a8805104020d74874830d0616009c0188011113a215c4eb8f6308ca3b8a013c00f051607d445489c91386345c458886f06b6172c01380fc803b005c948931c8013005c02f800a8007003c10684a9001e005c00d802b040200340c38029041a0e6401188a9002606d40e48575078e050c0048487000600744e489c3139e3624437887d19e620e41768934803b003c00b8013004622a4005800d005207240c381b50aea0f1c1068399005600742a8856f001211ec07f84bb057612dc000882314a20f7c31e8117020e0702001c00f001a00a42b7800908f603fc2518143002606d4240802b06ba000410081c90aea008c0c388a9085600bc4e489cb138622c4477898b059e171c2e58835000607fc3a54009801e005c00d8013004622a400680290392061c0da8575078e08341cc802b003a0d74000820106a2050c0168009006227244e78d8910fa33cc04782ed0db100c600b801b20f22f347dc86d88013003c0da889d1072275c4bc8d8911de1b8c2d280a5042a0022016c00f00560d74000800d005208340c380231152004c0da81c90aea0f1c0a1842b005e27244e189791b120b3c3718cf91096086c016402f801e005c00d841b0026008c454800b001a00a40e48187036a15d41e3820d073200ac00e8551000208040a19079104629447dc88d107be18f429a847f022e041c22a806b049e005200ec00f002e006c0008201036a15d40a18619084644244e489cb1386273c3de8d8904da21bc43e8cf3011e0072015c00f041a002c0a18261046100a6007800b0286091c0a6401f801e005c01188a923f626dc8539109037e00a2006c00f04e6005c0078013036a007c0e48575004604c44548143001615bc303805f004207d4145802b04020d7401780310c7a003406881348063003c00b801b06ba08040da8575028629449dc891d13921efc3de868111fd00360078017070207d4106856f0016004c0da81c90aea008c31e86490c9600c42cf800d08f6120407f84bb096e005415c8039006a275c4ea8c61208a269c83c803e806b003c00d8017051607d44548c111b6a004441e86d9006a3f4483c4039842222249b3809e8063003c00b801b051607d40e481b50c92192c01886e304ba086c132802d0db2231400889d713ba345c43e83eb06b5004600788a9002203f2018c00f002e0a2c0e488a912ee25ec437887d01fa30446da82ed0f7e00b4425402f801e005c1ae8551070e3f4430c402b801e005c00586070ade008c4548051063215446ff80e5214d00860078017001605fc3038041011a1814026855103d2036488484b719b1007e00781430466002a009c855001e004c00580f901ea0724015857d01ee02444548677003e07d429d89d71a2e22c404a8187237203a41c080210bee1542015c013001603e48a68d4b00d2024407b8531017a007c01585bf0926049410c811a8057002c009802580a2033a00fc00b002603dc5468056802721540078013030e22a4012802b03ea0a2c00f939d039100ae00781430056053200fc01f021a29fa015c00f002e009400f810d1152004c0a1800b178215bc2fc807f008e072413384e3040219dc05d863d229a16dc871816702be33ea012c12b003f003c00b801b1152004c0c381430b36154410683e708460e6400f81f5070e00940e48ce31216345c630891713ae3fe483c8c6f1b7a27bc3be818b10c90096007801703ea108c1f3800b0b0e17945e08c5118c2245c7fc861918de0eec3b287c70c7a) (ReplayFast.packedGroup 4 0x189a003c005001e000c1068019000e1f5409f843f088231541404007801e005c002801b000600641d880130da6083445482f1003a07240068677003e07d414583810a7627544ee8c61125a21f40c782ed004206d400886410d0a1ea491c88cd0f2e001c0d888b9061a0592010c00f000622a400f828b07020834178801d039200340fa853b13ba21f422c83df00320434009813d00c24a2a00fc00f002e00740e4800d0afa22a433b80190026007c0da80210eca1e2c0508045025e106c0ae81168043007c00680191a0e00742cc8021001e00dc0014021800a006483d80130dce0e9424b848d087604bc0ab401f800a00641bd8012801b001400c810d002605cc006878b1f9a04bc081817528264bdc0b58c6d0ab21d5c1db400d800a004c00c8173021a0b5483d817b015a00cc097844f25ee09fc2ac800c803b000c002800f002e08341788019021a004c31d93a914fe056414381b5049a092c227828b0702431a00cc005001e000c009820d0016042c1404013800202c2006c3e501c5002e00080b28013005c1f3904d104d001600783ad0007000400781d08003215400780170006002c07c8013036a22a400481c90aea0014320867721361544000816f19ba20ec846841b0f5204dc0a0870328a2128c6434001801e001400480210002)) (q (ReplayFast.packedGroup 3 0x4400280170002000c007801301ee06d43208551001207d4a72820c8013005c00680110006003c00280010016154400f801b002603dc0da86411aa2272c4cf8057041a166417887fb0ab600743ef87e114fa00540b48187008e0e6426e8009017e030c0ee840a803f000c0088001002e003c0058005000e006c00980f70f521fd438184bb096e05e409d85990172030c00e81f5070226dc2a8934502b605041ee401d800a002c8f191bc8037003c008800b001a000c00b8005002603dc0da86410aee054460684bd0fc21c2468a847b227e1baa00cc89b07b90046011800a801b001c00782008003001c00b8001001e) (ReplayFast.packedGroup 1 0x1800f006e0044003800b000a004c07b801b0002043401d88130b32453c25d84b7268a030c00c879c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477624 : (runProg 6 (evenMask 217) (s2477624,get4 s2477624 0) p2477624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h84 h112 h113 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477624 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z2893 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3917,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1506,Z2264⟩,⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z3991,Z1041,Z1041⟩,Z1701,Z2401⟩,⟨⟨Z480,Z3564,Z480,Z480⟩,⟨(R u57 Z1220 57),Z4063,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1886,Z2639⟩,⟨⟨(R Z628 u69 69),Z3789,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1380 32),Z4154,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2080 57),Z2776⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3935,Z866,Z866⟩,(R u32 Z1537 32),(R Z2301 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z4009,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2425⟩,⟨⟨Z513,Z3614,Z513,Z513⟩,⟨(R u121 Z1258 121),Z4083,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1935 70),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z668 70),Z3830,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R (R Z2138 u44 44) u58 58),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3955,Z916,Z916⟩,Z1576,Z2335⟩,⟨⟨(R u65 Z411 65),Z3467,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z4027,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨Z556,Z3684,Z556,Z556⟩,⟨Z1307,Z4112,Z1307,Z1307⟩,(R u7 Z1976 7),Z2706⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),(R Z2169 u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3317,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u52 Z958 52),Z3973,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1640,Z2365⟩,⟨⟨Z451,Z3510,Z451,Z451⟩,⟨(R u71 Z1155 71),(R Z4045 u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1850 u116 116),(R u52 Z2557 52)⟩,⟨⟨Z596,Z3742,Z596,Z596⟩,⟨Z1353,Z4130,Z1353,Z1353⟩,(R Z2035 u48 48),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u32 Z751 32),Z3896,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1482 32),(R Z2221 u123 123),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2926 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u112 Z2268 112)⟩,⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3995,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,(R u112 Z2410 112)⟩,⟨⟨Z490,Z3572,Z490,Z490⟩,⟨(R u57 Z1229 57),Z4068,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1895,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3805,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1384,Z4158,Z1384,Z1384⟩,(R u121 Z2096 121),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3940,Z880,Z880⟩,(R u32 Z1541 32),Z2309⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z522,Z3619,Z522,Z522⟩,⟨Z1269,Z4087,Z1269,Z1269⟩,(R u70 Z1944 70),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z676 70),Z3839,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2143 u44 44) u58 58),Z2806⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z3263 u123 123) u125 125),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z935,Z3959,Z935,Z935⟩,(R Z1582 u96 96),Z2346⟩,⟨⟨Z424,Z3472,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4031,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1795,(R u57 Z2502 57)⟩,⟨⟨Z564,Z3708,Z564,Z564⟩,⟨(R Z1318 u122 122),Z4117,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1991 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3876,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,(R (R Z2193 u44 44) u59 59),Z2835⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3321,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3977,Z972,Z972⟩,(R u1 Z1659 1),(R u112 Z2369 112)⟩,⟨⟨Z459,Z3521,Z459,Z459⟩,⟨(R u32 Z1168 32),Z4049,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1860,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z605 u5 5),Z3750,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1360,Z4135,Z1360,Z1360⟩,(R u112 Z2045 112),Z2755⟩,⟨⟨(R u112 Z772 112),Z3903,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1486,Z2252,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2944 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3927,Z845,Z845⟩,(R Z1528 u96 96),Z2278⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1725,(R u112 Z2414 112)⟩,⟨⟨Z500,Z3578,Z500,Z500⟩,⟨(R u57 Z1235 57),Z4073,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1905,(R u52 Z2649 52)⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1388 32),Z4162,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u121 Z2104 121),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z895 u84 84),(R Z3945 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1549,Z2320⟩,⟨⟨Z391,Z3437,Z391,Z391⟩,⟨(R u70 Z1100 70),Z4017,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z527,Z3633,Z527,Z527⟩,⟨(R Z1292 u58 58),Z4103,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),(R u52 Z2665 52)⟩,⟨⟨Z686,Z3858,Z686,Z686⟩,Z1428,Z2150,Z2810⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u128 Z3295 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z945 u84 84),Z3965,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u32 Z1589 32),(R u112 Z2356 112)⟩,⟨⟨Z434,Z3495,Z434,Z434⟩,⟨(R u71 Z1139 71),(R Z4036 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1821 u44 44),Z2511⟩,⟨⟨Z574,Z3718,Z574,Z574⟩,⟨Z1322,Z4121,Z1322,Z1322⟩,(R u71 Z2000 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2198,Z2839⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,(R Z3981 u84 84),Z1019,Z1019⟩,(R u65 Z1675 65),Z2380⟩,⟨⟨Z468,Z3534,Z468,Z468⟩,⟨(R u32 Z1181 32),Z4054,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,⟨(R Z1372 u123 123),Z4139,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2060,Z2760⟩,⟨⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R u112 Z2256 112),(R u52 Z2860 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3097 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3931,Z856,Z856⟩,(R Z1533 u96 96),Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3408,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z4005,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1733,Z2420⟩,⟨⟨Z506,Z3593,Z506,Z506⟩,⟨(R u121 Z1251 121),Z4078,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1918 6),(R u52 Z2653 52)⟩,⟨⟨Z656,Z3826,Z656,Z656⟩,⟨(R u32 Z1392 32),Z4166,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2112,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3949,Z902,Z902⟩,Z1571,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3446,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1110,Z4022,Z1110,Z1110⟩,Z1777,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R Z550 u44 44),Z3656,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1296,Z4108,Z1296,Z1296⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨(R u7 Z695 7),Z3862,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1445,(R Z2164 u122 122),Z2817⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 (R u112 Z3302 112) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3969,Z952,Z952⟩,(R (R u32 Z1609 32) u64 64),Z2360⟩,⟨⟨Z443,Z3503,Z443,Z443⟩,⟨(R u71 Z1148 71),(R Z4041 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1846 u116 116),Z2548⟩,⟨⟨Z578,Z3733,Z578,Z578⟩,⟨(R Z1346 u59 59),Z4126,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2742⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2214,Z2845⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3335,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3985,Z1032,Z1032⟩,(R Z1687 u113 113),Z2395⟩,⟨⟨Z473,Z3550,Z473,Z473⟩,⟨(R Z1213 u96 96),Z4059,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1880,Z2606⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,⟨(R u32 Z1376 32),Z4150,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u57 Z2072 57),Z2767⟩,⟨⟨(R u1 Z804 1),Z3911,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1496 32),(R u112 Z2260 112),Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z2899 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2265⟩,⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z3992,Z1043,Z1043⟩,Z1704,(R Z2404 u48 48)⟩,⟨⟨Z481,Z3566,Z481,Z481⟩,⟨(R u57 Z1223 57),Z4065,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z633,Z3795,Z633,Z633⟩,⟨(R u32 Z1381 32),Z4155,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2081 57),Z2780⟩⟩,⟨⟨⟨Z35,(R (R (R Z3180 u58 58) u61 61) u64 64),Z35,Z35⟩,⟨Z868,Z3936,Z868,Z868⟩,(R u32 Z1538 32),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3422,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,Z4010,Z1079,Z1079⟩,Z1746,Z2427⟩,⟨⟨Z516,Z3615,Z516,Z516⟩,⟨(R u121 Z1260 121),Z4084,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1938 70),(R u52 Z2658 52)⟩,⟨⟨(R u70 Z670 70),Z3833,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,(R (R Z2140 u44 44) u58 58),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z3245 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3956,Z919,Z919⟩,Z1578,Z2336⟩,⟨⟨(R u65 Z412 65),Z3469,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1122 7),Z4028,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z559,Z3689,Z559,Z559⟩,⟨Z1309,Z4113,Z1309,Z1309⟩,(R u7 Z1977 7),Z2707⟩,⟨⟨(R u7 Z704 7),Z3873,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),Z2170,Z2824⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3318,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u52 Z960 52),Z3974,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u1 Z1644 1),(R u112 Z2366 112)⟩,⟨⟨Z453,Z3512,Z453,Z453⟩,⟨(R u71 Z1156 71),(R Z4046 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1851 u116 116),(R Z2566 u58 58)⟩,⟨⟨Z599,Z3743,Z599,Z599⟩,⟨Z1354,Z4131,Z1354,Z1354⟩,(R u112 Z2039 112),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z761 u48 48),Z3899,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1483 32),(R Z2222 u123 123),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2927 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),Z3922,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2269⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z3996,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,(R u112 Z2411 112)⟩,⟨⟨Z493,Z3574,Z493,Z493⟩,⟨(R u57 Z1231 57),Z4070,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3806,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1385,Z4159,Z1385,Z1385⟩,(R u121 Z2098 121),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3942,Z889,Z889⟩,(R u32 Z1543 32),Z2313⟩,⟨⟨(R u1 Z382 1),Z3432,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z524,Z3620,Z524,Z524⟩,⟨Z1275,Z4088,Z1275,Z1275⟩,(R u70 Z1947 70),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z677 70),Z3840,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1423 u84 84) u96 96),Z2145,Z2807⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z3291 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3960,Z937,Z937⟩,(R Z1583 u96 96),Z2348⟩,⟨⟨Z425,Z3488,Z425,Z425⟩,⟨(R u7 Z1129 7),(R Z4032 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,(R u57 Z2503 57)⟩,⟨⟨Z565,Z3710,Z565,Z565⟩,⟨(R Z1319 u122 122),Z4118,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1994 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3877,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R (R Z2194 u44 44) u59 59),Z2836⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3322,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,Z1661,(R u112 Z2371 112)⟩,⟨⟨Z460,Z3522,Z460,Z460⟩,⟨(R u32 Z1172 32),Z4051,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1863,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z607,Z3752,Z607,Z607⟩,⟨Z1365,Z4136,Z1365,Z1365⟩,(R u112 Z2048 112),Z2756⟩,⟨⟨(R u112 Z778 112),Z3904,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1487,Z2253,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3928,Z847,Z847⟩,(R Z1529 u96 96),Z2280⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,(R u112 Z2415 112)⟩,⟨⟨Z501,Z3579,Z501,Z501⟩,⟨Z1237,Z4074,Z1237,Z1237⟩,(R u6 Z1912 6),(R u52 Z2650 52)⟩,⟨⟨(R u6 Z650 6),Z3823,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4163,Z1389,Z1389⟩,(R u121 Z2106 121),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3211,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z897 u84 84),(R Z3946 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1550,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3441,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4018,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z528,Z3635,Z528,Z528⟩,⟨(R Z1293 u58 58),Z4104,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,(R u52 Z2666 52)⟩,⟨⟨(R u7 Z688 7),Z3859,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,Z2152,Z2811⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 (R u112 Z3296 112) 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z947 u84 84),Z3966,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u32 Z1590 32),(R u112 Z2357 112)⟩,⟨⟨Z437,Z3498,Z437,Z437⟩,⟨(R u71 Z1142 71),(R Z4037 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,Z2541⟩,⟨⟨Z575,Z3719,Z575,Z575⟩,⟨Z1339,Z4122,Z1339,Z1339⟩,(R u71 Z2002 71),Z2729⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,Z2200,Z2840⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3328,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),(R Z3982 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨Z469,Z3540,Z469,Z469⟩,⟨Z1186,Z4056,Z1186,Z1186⟩,(R Z1875 u5 5),(R u52 Z2595 52)⟩,⟨⟨Z613,Z3769,Z613,Z613⟩,⟨(R Z1373 u123 123),Z4147,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2064,Z2761⟩,⟨⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1492 32),Z2257,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3932,Z858,Z858⟩,Z1534,Z2291⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3410,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1736,Z2421⟩,⟨⟨Z507,Z3596,Z507,Z507⟩,⟨(R u121 Z1252 121),Z4079,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1920 6),(R u52 Z2654 52)⟩,⟨⟨(R u70 Z661 70),Z3827,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1393 32),Z4167,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2117,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3950,Z903,Z903⟩,Z1572,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3447,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z4023,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R Z551 u44 44),Z3661,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1297,Z4109,Z1297,Z1297⟩,(R u7 Z1968 7),Z2701⟩,⟨⟨(R u7 Z697 7),Z3863,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),(R Z2166 u122 122),Z2818⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 (R u112 Z3304 112) 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z3970,Z954,Z954⟩,(R (R u32 Z1610 32) u64 64),Z2361⟩,⟨⟨Z446,Z3505,Z446,Z446⟩,⟨(R u71 Z1150 71),(R Z4042 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1847,Z2551⟩,⟨⟨Z579,Z3735,Z579,Z579⟩,⟨(R Z1347 u59 59),Z4127,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z735,Z3885,Z735,Z735⟩,(R Z1479 u125 125),(R Z2217 u123 123),Z2846⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3337,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z3986,Z1035,Z1035⟩,Z1693,Z2396⟩,⟨⟨Z474,Z3553,Z474,Z474⟩,⟨(R (R Z1214 u84 84) u96 96),Z4060,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,Z1881,Z2607⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,⟨Z1377,Z4151,Z1377,Z1377⟩,(R u57 Z2074 57),Z2768⟩,⟨⟨(R u1 Z806 1),Z3912,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1497 32),(R u112 Z2261 112),(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z2900 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,(R u112 Z2266 112)⟩,⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3993,Z1045,Z1045⟩,Z1707,(R Z2406 u48 48)⟩,⟨⟨Z484,Z3569,Z484,Z484⟩,⟨(R u57 Z1225 57),Z4066,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1890,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3801,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1382 32),Z4156,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u57 Z2083 57),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3937,Z876,Z876⟩,(R u32 Z1539 32),Z2304⟩,⟨⟨(R u1 Z376 1),Z3424,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4011,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2434⟩,⟨⟨Z519,Z3616,Z519,Z519⟩,⟨(R u121 Z1261 121),Z4085,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1940 70),(R u52 Z2659 52)⟩,⟨⟨(R u70 Z673 70),Z3835,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R (R Z2141 u44 44) u58 58),Z2804⟩⟩,⟨⟨⟨Z161,(R u128 Z3246 128),Z161,Z161⟩,⟨Z921,Z3957,Z921,Z921⟩,Z1579,Z2337⟩,⟨⟨Z417,Z3470,Z417,Z417⟩,⟨(R u7 Z1124 7),Z4029,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨Z561,Z3696,Z561,Z561⟩,⟨Z1312,Z4114,Z1312,Z1312⟩,(R u7 Z1978 7),Z2713⟩,⟨⟨(R u7 Z706 7),Z3874,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,Z2183,Z2829⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3319,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u52 Z964 52),Z3975,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1653 1),(R u112 Z2367 112)⟩,⟨⟨Z454,Z3517,Z454,Z454⟩,⟨Z1158,(R Z4047 u84 84),Z1158,Z1158⟩,Z1852,Z2586⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1356,Z4133,Z1356,Z1356⟩,(R u112 Z2042 112),Z2753⟩,⟨⟨Z766,Z3900,Z766,Z766⟩,(R u32 Z1484 32),(R u112 Z2250 112),Z2854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2928 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z3925,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,Z2273⟩,⟨⟨Z315,Z3382,Z315,Z315⟩,⟨(R Z1054 u69 69),Z3997,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1722,(R u112 Z2412 112)⟩,⟨⟨Z495,Z3575,Z495,Z495⟩,⟨(R u57 Z1232 57),Z4071,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3811,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1386 32),Z4160,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u121 Z2100 121),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3198 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z892 u84 84),Z3943,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u32 Z1544 32),Z2315⟩,⟨⟨(R u1 Z385 1),Z3433,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),(R Z4015 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z525,Z3623,Z525,Z525⟩,⟨Z1290,Z4089,Z1290,Z1290⟩,(R u70 Z1949 70),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z679 70),Z3841,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1426 u84 84) u96 96),Z2147,Z2808⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z3292 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z3961,Z939,Z939⟩,(R Z1584 u96 96),(R Z2351 u48 48)⟩,⟨⟨Z431,Z3489,Z431,Z431⟩,⟨(R u7 Z1130 7),(R Z4033 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R u57 Z2505 57)⟩,⟨⟨Z567,Z3713,Z567,Z567⟩,⟨(R Z1320 u122 122),Z4119,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1997 71),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3878,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,(R (R Z2195 u44 44) u59 59),Z2837⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3323,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z3979,Z1013,Z1013⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨(R u32 Z1174 32),Z4052,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1866,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,⟨(R Z1370 u123 123),Z4137,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u112 Z2051 112),Z2757⟩,⟨⟨(R Z786 u96 96),(R Z3905 u84 84),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1488,(R u112 Z2254 112),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3929,Z849,Z849⟩,(R Z1530 u96 96),Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3388,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z4003,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1730,(R u112 Z2416 112)⟩,⟨⟨Z503,Z3589,Z503,Z503⟩,⟨(R u121 Z1246 121),Z4075,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1914 6),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z651 6),Z3824,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1390,Z4164,Z1390,Z1390⟩,(R u121 Z2107 121),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3231,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3947,Z898,Z898⟩,Z1552,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3443,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4020,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z530,Z3641,Z530,Z530⟩,⟨(R Z1294 u58 58),Z4106,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,(R u52 Z2667 52)⟩,⟨⟨(R u7 Z691 7),Z3860,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1436,Z2158,Z2814⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 (R u112 Z3298 112) 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z948 u84 84),Z3967,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u32 Z1595 32),(R u112 Z2358 112)⟩,⟨⟨Z440,Z3500,Z440,Z440⟩,⟨(R u71 Z1144 71),(R Z4038 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,(R u52 Z2545 52)⟩,⟨⟨Z576,Z3722,Z576,Z576⟩,⟨(R Z1344 u59 59),Z4123,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2730⟩,⟨⟨(R u71 Z729 71),Z3882,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),Z2209,Z2843⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3331,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1681 65),Z2393⟩,⟨⟨Z471,Z3545,Z471,Z471⟩,⟨Z1193,Z4057,Z1193,Z1193⟩,(R Z1876 u5 5),(R u52 Z2597 52)⟩,⟨⟨Z616,Z3773,Z616,Z616⟩,⟨(R Z1374 u123 123),Z4148,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2067 57),Z2762⟩,⟨⟨(R u1 Z800 1),Z3909,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1493 32),Z2258,(R u52 Z2866 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3933,Z860,Z860⟩,(R u32 Z1535 32),(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3412,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1741,Z2422⟩,⟨⟨Z510,Z3602,Z510,Z510⟩,⟨(R u121 Z1255 121),Z4080,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1924 6),(R u52 Z2655 52)⟩,⟨⟨(R u70 Z664 70),Z3828,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1394 32),Z2124,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3235 u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3951,Z907,Z907⟩,Z1573,Z2329⟩,⟨⟨(R u65 Z408 65),Z3456,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1116 7),Z4025,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,(R u112 Z2483 112)⟩,⟨⟨(R Z552 u44 44),Z3663,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1298,Z4110,Z1298,Z1298⟩,(R u7 Z1973 7),Z2703⟩,⟨⟨(R u7 Z700 7),Z3864,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),(R Z2167 u122 122),Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 (R u112 Z3307 112) 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z955 52),Z3971,(R u52 Z955 52),(R u52 Z955 52)⟩,(R (R u32 Z1612 32) u64 64),Z2362⟩,⟨⟨Z448,Z3508,Z448,Z448⟩,⟨(R u71 Z1152 71),(R Z4043 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1848 u116 116),(R u52 Z2553 52)⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,⟨(R Z1348 u59 59),Z4128,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2014,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,(R Z1480 u125 125),(R Z2219 u123 123),Z2847⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,Z1695,Z2398⟩,⟨⟨Z477,Z3559,Z477,Z477⟩,⟨(R (R Z1215 u84 84) u96 96),Z4061,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,Z1883,Z2610⟩,⟨⟨Z625,Z3786,Z625,Z625⟩,⟨Z1378,Z4152,Z1378,Z1378⟩,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u1 Z808 1),Z3915,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,(R u112 Z2262 112),(R u128 Z2887 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2908 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3920,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,(R u112 Z2267 112)⟩,⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3994,Z1048,Z1048⟩,Z1710,(R u112 Z2409 112)⟩,⟨⟨Z486,Z3570,Z486,Z486⟩,⟨(R u57 Z1226 57),Z4067,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1892,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u6 Z638 6),Z3803,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1383,Z4157,Z1383,Z1383⟩,(R u121 Z2093 121),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3182 u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3938,Z878,Z878⟩,(R u32 Z1540 32),Z2307⟩,⟨⟨(R u1 Z377 1),Z3425,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,(R u112 Z2463 112)⟩,⟨⟨Z521,Z3617,Z521,Z521⟩,⟨Z1263,Z4086,Z1263,Z1263⟩,(R u70 Z1941 70),(R u52 Z2660 52)⟩,⟨⟨(R u70 Z674 70),Z3837,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,(R Z2142 u58 58),Z2805⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u128 Z3247 128),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z924,Z3958,Z924,Z924⟩,(R Z1581 u96 96),Z2339⟩,⟨⟨Z421,Z3471,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4030,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1794,(R u57 Z2499 57)⟩,⟨⟨Z563,Z3707,Z563,Z563⟩,⟨(R Z1317 u122 122),Z4116,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1979,Z2719⟩,⟨⟨Z709,Z3875,Z709,Z709⟩,Z1457,(R (R Z2191 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3320,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u52 Z970 52),Z3976,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u1 Z1656 1),(R u112 Z2368 112)⟩,⟨⟨Z457,Z3519,Z457,Z457⟩,⟨Z1163,Z4048,Z1163,Z1163⟩,Z1857,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1359,Z4134,Z1359,Z1359⟩,Z2043,Z2754⟩,⟨⟨(R u112 Z769 112),Z3902,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1485 32),Z2251,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z840 u113 113),Z3926,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1526,Z2276⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,Z1724,(R u112 Z2413 112)⟩,⟨⟨Z496,Z3577,Z496,Z496⟩,⟨(R u57 Z1234 57),Z4072,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1904 u69 69),(R u52 Z2648 52)⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1387 32),Z4161,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u121 Z2102 121),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3199 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z894 u84 84),Z3944,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1547,Z2317⟩,⟨⟨(R u1 Z386 1),Z3434,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4016,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z526,Z3625,Z526,Z526⟩,⟨(R Z1291 u58 58),Z4102,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),(R u52 Z2664 52)⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,(R (R Z1427 u84 84) u96 96),Z2148,Z2809⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 (R u112 Z3293 112) 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z3962,Z942,Z942⟩,(R Z1585 u96 96),(R Z2353 u48 48)⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨Z1132,(R Z4034 u84 84),Z1132,Z1132⟩,(R u52 Z1802 52),(R u57 Z2506 57)⟩,⟨⟨Z570,Z3716,Z570,Z570⟩,⟨(R Z1321 u122 122),Z4120,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1999 71),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3879,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R Z2196 u59 59),Z2838⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3324,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1015,Z3980,Z1015,Z1015⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z466,Z3531,Z466,Z466⟩,⟨(R u32 Z1178 32),Z4053,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1869,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,⟨(R Z1371 u123 123),Z4138,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u112 Z2054 112),Z2758⟩,⟨⟨Z792,(R Z3906 u84 84),Z792,Z792⟩,Z1490,(R u112 Z2255 112),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3930,Z854,Z854⟩,(R Z1531 u96 96),Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3390,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z4004,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1731,(R u112 Z2418 112)⟩,⟨⟨Z504,Z3591,Z504,Z504⟩,⟨(R u121 Z1249 121),Z4076,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1915 6),(R u52 Z2652 52)⟩,⟨⟨(R u6 Z653 6),Z3825,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4165,Z1391,Z1391⟩,(R u121 Z2109 121),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3948,Z900,Z900⟩,Z1553,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3445,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z4021,Z1105,Z1105⟩,Z1775,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z533,Z3651,Z533,Z533⟩,⟨(R Z1295 u58 58),Z4107,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1965 7),(R u52 Z2673 52)⟩,⟨⟨(R u7 Z694 7),Z3861,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1442,Z2161,Z2815⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3301 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u84 84),Z3968,(R Z949 u84 84),(R Z949 u84 84)⟩,(R u32 Z1601 32),(R u112 Z2359 112)⟩,⟨⟨Z442,Z3501,Z442,Z442⟩,⟨(R u71 Z1146 71),(R Z4039 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1829,Z2547⟩,⟨⟨Z577,Z3724,Z577,Z577⟩,⟨(R Z1345 u59 59),Z4125,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2736⟩,⟨⟨(R u71 Z730 71),Z3883,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),Z2211,Z2844⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3333,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1030 u5 5),Z3984,(R Z1030 u5 5),(R Z1030 u5 5)⟩,(R u65 Z1684 65),Z2394⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨(R (R Z1210 u84 84) u96 96),Z4058,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z1879,(R u52 Z2601 52)⟩,⟨⟨Z618,Z3775,Z618,Z618⟩,⟨Z1375,Z4149,Z1375,Z1375⟩,(R u57 Z2070 57),Z2764⟩,⟨⟨(R u1 Z802 1),Z3910,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1494 32),Z2259,(R u52 Z2872 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3178,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3934,Z863,Z863⟩,(R u32 Z1536 32),(R Z2299 u61 61)⟩,⟨⟨Z368,Z3415,Z368,Z368⟩,⟨(R u6 Z1076 6),Z4008,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1742,Z2424⟩,⟨⟨Z512,Z3613,Z512,Z512⟩,⟨(R u121 Z1257 121),Z4081,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1925 6),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z667 70),Z3829,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,Z2135,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3952,Z913,Z913⟩,Z1575,Z2334⟩,⟨⟨(R u65 Z409 65),Z3462,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1118 7),Z4026,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨(R Z553 u44 44),Z3670,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1306,Z4111,Z1306,Z1306⟩,(R u7 Z1974 7),Z2704⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),(R Z2168 u122 122),Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 (R Z3312 u96 96) 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z3972,Z957,Z957⟩,(R (R u32 Z1613 32) u64 64),Z2363⟩,⟨⟨Z450,Z3509,Z450,Z450⟩,⟨(R u71 Z1153 71),(R Z4044 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1849 u116 116),(R u52 Z2554 52)⟩,⟨⟨Z590,Z3739,Z590,Z590⟩,⟨Z1351,Z4129,Z1351,Z1351⟩,(R Z2033 u48 48),(R Z2750 u125 125)⟩,⟨⟨(R u32 Z745 32),Z3895,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,(R Z2220 u123 123),Z2849⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,Z1698,Z2399⟩,⟨⟨Z478,Z3563,Z478,Z478⟩,⟨Z1216,Z4062,Z1216,Z1216⟩,Z1884,(R Z2620 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3787,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1379,Z4153,Z1379,Z1379⟩,(R u57 Z2078 57),Z2771⟩,⟨⟨(R u1 Z809 1),Z3916,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,Z2263,Z2888⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477624 ok2477624)
