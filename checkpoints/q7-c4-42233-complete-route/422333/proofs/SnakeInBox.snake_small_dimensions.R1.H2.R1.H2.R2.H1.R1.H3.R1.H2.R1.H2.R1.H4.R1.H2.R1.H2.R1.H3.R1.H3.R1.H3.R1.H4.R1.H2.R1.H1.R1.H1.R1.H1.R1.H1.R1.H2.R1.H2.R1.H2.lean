import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1876667 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 119856968712216) (lf 548883) (lf 548883)) (lf 3691405347) (lf 1777753) (lf 140754200363224)) (node (node (lf 46732801155093) (lf 139651399532616) (lf 46732801155093) (lf 46732801155093)) (lf 1135011022429913260) (lf 139103322218715) (lf 3227925)) (node (lf 10805813403) (lf 118211393167559) (lf 9445746397716005191888) (lf 3391845)) (node (lf 2751782949) (lf 7449747535) (lf 1630362445917274154) (lf 14362386518))) (node (node (node (lf 1613957) (lf 15301640232) (lf 1613957) (lf 1613957)) (lf 30239992635415) (lf 119311441764553) (lf 69826438225983)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 139650796044462) (lf 53332690034767) (lf 3522875)) (node (lf 12819112095) (lf 128107668906183) (lf 1603340847951945796) (lf 3441009)) (node (lf 1053944578930204834) (lf 1712209) (lf 8389500973) (lf 10201653272))) (node (node (node (lf 918828892453732484) (lf 136351522422836) (lf 918828892453732484) (lf 918828892453732484)) (lf 1531963) (lf 52233044189259) (lf 141304291885304)) (node (node (lf 7969714099905612644488) (lf 136354743648356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1663171) (lf 140202833862875) (lf 3195211)) (node (lf 1008894837821505680) (lf 12175328513094859710530) (lf 13208364209916567142438) (lf 3506553)) (node (lf 15906218149) (lf 5839151171) (lf 8523735143) (lf 15704342535))) (node (node (node (lf 1712273) (lf 116560715481146) (lf 1712273) (lf 1712273)) (lf 4094124077) (lf 68725987057755) (lf 3547567)) (node (lf 102815008776339) (lf 7822338331541218279556) (lf 9371954918370892693662) (lf 3490135)) (node (lf 55528894308389) (lf 7315497029) (lf 7047258153) (lf 3539327)) (node (lf 12819226791) (lf 120960574849172) (lf 1144045712696787118) (lf 14362001425)))) (node (node (node (node (lf 1597575) (lf 128653061865496) (lf 1597575) (lf 1597575)) (lf 1482805) (lf 48934106603545) (lf 208915598639164)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (lf 1564735) (lf 121510733455517) (lf 3277083)) (node (lf 10805813397) (lf 8486430125394151096454) (lf 9445746397715736690848) (lf 3359079)) (node (lf 58827831877675) (lf 6375989319) (lf 15772246187) (lf 15435874309))) (node (node (node (lf 1122439) (lf 16912449576) (lf 1122439) (lf 1122439)) (lf 450601) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 47832446984211) (lf 126458467762266) (lf 47832446984211) (lf 47832446984211)) (lf 4228358193) (lf 69825498701911) (lf 3178821)) (node (lf 14966579355) (lf 128107668971721) (lf 13134568226422339960868) (lf 3359091)) (node (lf 3020251173) (lf 6510223437) (lf 139104127639725) (lf 12080701492))) (node (node (node (lf 1695879) (lf 13422362678) (lf 1695879) (lf 1695879)) (lf 11584834533905444192282) (lf 122610379350219) (lf 3162371)) (node (node (lf 972865490711117960) (lf 136354877866086) (lf 972865490711117960) (lf 972865490711117960)) (lf 55531042021443) (lf 140202833862863) (lf 3178833)) (node (lf 2885984291) (lf 129207314784459) (lf 1071984270166769830) (lf 3391869)) (node (lf 3288719403) (lf 12544200349672429731908) (lf 8523735087) (lf 16912539772))) (node (node (node (lf 5570207763) (lf 126456320278586) (lf 5570207763) (lf 5570207763)) (lf 68723570860061) (lf 68725718605901) (lf 3244301)) (node (lf 837756402579759250) (lf 8412670172896167501956) (lf 53332689952801) (lf 3490139)) (node (lf 125906229502117) (lf 15906480331) (lf 136904835916005) (lf 10201636888)) (node (lf 3288719405) (lf 52232641470535) (lf 1657385143260479536) (lf 15435874321)))) (node (node (node (node (lf 873787397950718084) (lf 12080021544) (lf 873787397950718084) (lf 873787397950718084)) (lf 12617949348) (lf 66526426882121) (lf 141304224653533)) (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 8523341871) (lf 123709890928797) (lf 3309861)) (node (lf 14832345237) (lf 44535120453701) (lf 1876131) (lf 3506535)) (node (lf 129204361732267) (lf 16040730831) (lf 8389501035) (lf 16643981317))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 8120623145) (lf 136903762026697) (lf 140203773386943)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 4765294659) (lf 69825364451415) (lf 3211591)) (node (lf 8191210140627843104918) (lf 8560262138234951729288) (lf 130307766132933) (lf 3506547)) (node (lf 7315234853) (lf 941365585509941392) (lf 1135037413930598572) (lf 13422878792))) (node (node (node (lf 927837191354318982) (lf 15033172022) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015911211163) (lf 122060556427466) (lf 3227907)) (node (node (lf 50031738724379) (lf 138554169589866) (lf 50031738724379) (lf 50031738724379)) (lf 55531042086981) (lf 140202699612367) (lf 3391829)) (node (lf 1351843) (lf 981897982156300482) (lf 57731273498665) (lf 3506557)) (node (lf 7449468971) (lf 12544200349672429617172) (lf 140203773485287) (lf 327697))) (node (node (node (lf 82814444134824463330082835) (lf 116561655005256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103916399665325) (lf 53332555767837) (lf 3162383)) (node (lf 4093878299) (lf 56630687899719) (lf 12986944727638820388896) (lf 3342687)) (node (lf 56627600613411) (lf 14832738501) (lf 136355080093924) (lf 12080685108)) (node (lf 401453) (lf 12617996333166656798742) (lf 24830951474) (lf 17046683665)))) (node (node (node (node (lf 565253) (lf 14227767336) (lf 565253) (lf 565253)) (lf 103366241058964) (lf 53332287332377) (lf 140754468831420)) (node (node (lf 7822122132367603810436) (lf 125358687682646) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 69823216672799) (lf 9298167940976811278492) (lf 3244331)) (node (lf 4228112411) (lf 99135754527523827993837576) (lf 1925315) (lf 3457387)) (node (lf 129205167055019) (lf 14966972615) (lf 8389501029) (lf 17046683653))) (node (node (node (lf 9887797121271134814212) (lf 123157382692916) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3557105689) (lf 136904298930329) (lf 140203706269886)) (node (node (lf 963857191877664902) (lf 138553498501216) (lf 963857191877664902) (lf 963857191877664902)) (lf 13624713411) (lf 69825364418591) (lf 3408201)) (node (lf 6509830173) (lf 58829979623499) (lf 1892455) (lf 3408249)) (node (lf 15906218155) (lf 6107603027) (lf 7449960551) (lf 15033491552))) (node (node (node (lf 663569) (lf 16643981366) (lf 663569) (lf 663569)) (lf 103366643761306) (lf 122060489179290) (lf 3416479)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 117111747322053) (lf 9371954918371161194702) (lf 3359063)) (node (lf 55528088969251) (lf 7315497035) (lf 66527500755017) (lf 3408255)) (node (lf 12819243183) (lf 121510330671253) (lf 140203773452463) (lf 442385))) (node (node (node (lf 84672462880915) (lf 125357748158536) (lf 84672462880915) (lf 84672462880915)) (lf 139100906021021) (lf 105180088500219139439820828) (lf 3326223)) (node (lf 4093878293) (lf 98530627489893313900199942) (lf 141302345490593) (lf 3473761)) (node (lf 56628540137507) (lf 1695823) (lf 1925227) (lf 13422862408)) (node (lf 3691421747) (lf 122060287959190) (lf 140754200363224) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691405331) (lf 53332287348821) (lf 2072701)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 1135011022429913244) (lf 123709890977949) (lf 3277077)) (node (lf 10537361557) (lf 127008023060679) (lf 8302034753247350751392) (lf 3424613)) (node (lf 26940786647049) (lf 5302214727) (lf 130307900137643) (lf 15033475168))) (node (node (node (lf 188423) (lf 15435874344) (lf 188423) (lf 188423)) (lf 450613) (lf 136903762043093) (lf 210015244632158)) (node (node (lf 47830836387863) (lf 139652339056726) (lf 47830836387863) (lf 47830836387863)) (lf 139650796044446) (lf 69825498701915) (lf 3350935)) (node (lf 14966595743) (lf 128107132035269) (lf 1603340847951945764) (lf 3457393)) (node (lf 1053944579064422562) (lf 6510223439) (lf 68726792429645) (lf 327687))) (node (node (node (lf 9961593105864873607174) (lf 138550545711156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638710399019) (lf 12765570287955625001034) (lf 141304291885280)) (node (node (lf 972865490711134356) (lf 138553766936676) (lf 972865490711134356) (lf 972865490711134356)) (lf 1613893) (lf 123710025195679) (lf 3244363)) (node (lf 1008894837687255184) (lf 120410416455883) (lf 16040927463) (lf 3187075)) (node (lf 15906349229) (lf 5839151123) (lf 7449927759) (lf 15704580202))) (node (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 8389107771) (lf 53332555816989) (lf 3383707)) (node (lf 120407194820755) (lf 8412634141899923931268) (lf 1843297) (lf 3359067)) (node (lf 88253503491431971867082756) (lf 14027432139) (lf 57731139051561) (lf 1105925)) (node (lf 16040583343) (lf 990910679573102740) (lf 1144045712428351662) (lf 15033171985)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 29140480991253) (lf 53332287348809) (lf 1711436585126035516)) (node (node (lf 99516339626131) (lf 126458065109076) (lf 99516339626131) (lf 99516339626131)) (lf 4228341815) (lf 139103053766861) (lf 3490077)) (node (lf 12684894365) (lf 8486466154191170060422) (lf 1892581) (lf 3408231)) (node (lf 58827831894059) (lf 7449862223) (lf 1071986469458493610) (lf 15436128358))) (node (node (node (lf 1237127) (lf 17046683688) (lf 1237127) (lf 1237127)) (lf 450585) (lf 119311441666201) (lf 1720444884026638398)) (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 4228358177) (lf 53332690001951) (lf 3195205)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 15638241477) (lf 3391859)) (node (lf 3288703013) (lf 6510223433) (lf 139104127590605) (lf 442375))) (node (node (node (lf 1433759) (lf 14227767350) (lf 1433759) (lf 1433759)) (lf 105016045559979) (lf 122610379350171) (lf 3187075)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 46734412161093) (lf 122610245099727) (lf 3211601)) (node (lf 3422855203) (lf 120410416439491) (lf 1908841) (lf 3416479)) (node (lf 3288719399) (lf 12544200349672429731860) (lf 69826438324327) (lf 17046683655))) (node (node (node (lf 1812127763) (lf 128655343566906) (lf 1812127763) (lf 1812127763)) (lf 8389107765) (lf 68725718605853) (lf 3260685)) (node (lf 981871590655615122) (lf 1630279) (lf 12986944728738600517712) (lf 3277149)) (node (lf 1026915284114751620) (lf 14027432133) (lf 128108608659657) (lf 327685)) (node (lf 3288719401) (lf 12617996333166656897094) (lf 1657385142991847472) (lf 15704342545)))) (node (node (node (node (lf 1089541) (lf 442408) (lf 1089541) (lf 1089541)) (lf 12617949332) (lf 48934106505241) (lf 141304224653501)) (node (node (lf 117110136316053) (lf 139652204838996) (lf 117110136316053) (lf 117110136316053)) (lf 69823216705591) (lf 139103053717709) (lf 3326245)) (node (lf 14832607389) (lf 48933166964805) (lf 1925351) (lf 3359083)) (node (lf 102815948431523) (lf 13893198023) (lf 7315742765) (lf 16644087928))) (node (node (node (lf 40134926082057) (lf 116560312827956) (lf 40134926082057) (lf 40134926082057)) (lf 434217) (lf 119311307448473) (lf 140754603065566)) (node (node (lf 118208171532435) (lf 126458870415456) (lf 118208171532435) (lf 118208171532435)) (lf 5033730115) (lf 69825364451407) (lf 3227975)) (node (lf 1318945) (lf 8560262142083443769480) (lf 128108474179749) (lf 3539315)) (node (lf 7315365933) (lf 1008921229322190992) (lf 1067481769849749676) (lf 14228185172))) (node (node (node (lf 139273) (lf 15301640246) (lf 139273) (lf 139273)) (lf 104466222637226) (lf 122060556427418) (lf 3260675)) (node (node (lf 50031738740763) (lf 139653681234026) (lf 50031738740763) (lf 50031738740763)) (lf 97926090784102505085681668) (lf 140202699612319) (lf 3424597)) (node (lf 1368227) (lf 1053955576194228418) (lf 8121032807) (lf 3539325)) (node (lf 4228243495) (lf 121510599237829) (lf 140203773485263) (lf 1187880))) (node (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 103916399665309) (lf 68725987057693) (lf 3211535)) (node (lf 2214830101) (lf 47834057990211) (lf 141302345490653) (lf 3375457)) (node (lf 56628003282983) (lf 15906480325) (lf 128108541542600) (lf 442373)) (node (lf 401449) (lf 122610110881991) (lf 2039929) (lf 10200875032)))) (node (node (node (node (lf 1122437) (lf 14362001448) (lf 1122437) (lf 1122437)) (lf 4228309043) (lf 48933972287513) (lf 140754468700348)) (node (node (lf 7822230220957683957892) (lf 126458199326806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 140200551866543) (lf 9298167940976408625308) (lf 3359035)) (node (lf 6375858207) (lf 99135754527527676485877768) (lf 1925283) (lf 3285391)) (node (lf 129205167022243) (lf 16040714439) (lf 7315693645) (lf 17046741118))) (node (node (node (lf 1417373) (lf 125356405981236) (lf 1417373) (lf 1417373)) (lf 335897) (lf 136903761928345) (lf 141304359002361)) (node (node (lf 963857191810515078) (lf 139653010145376) (lf 963857191810515078) (lf 963857191810515078)) (lf 1614019) (lf 105784551419033653416149022) (lf 3424585)) (node (lf 6509830169) (lf 58829979639883) (lf 1612349146718330950) (lf 3424633)) (node (lf 11879686309) (lf 5704933443) (lf 8523735147) (lf 15301927012))) (node (node (node (lf 1187977) (lf 16912449590) (lf 1187977) (lf 1187977)) (lf 104466155389082) (lf 1810525) (lf 3449251)) (node (lf 120407194837147) (lf 125907840344261) (lf 8265145767599913156766) (lf 3408215)) (node (lf 55528357404707) (lf 5436448837) (lf 57731273269289) (lf 3441023)) (node (lf 11745452199) (lf 120960776315076) (lf 1144045712696983758) (lf 1187894))) (node (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 139100905971885) (lf 105181121531399715726917660) (lf 3522835)) (node (lf 6241361941) (lf 98531217785703672605851654) (lf 141302345474257) (lf 3490145)) (node (lf 56628540203047) (lf 5436465227) (lf 61030211084363) (lf 14227767301)) (node (lf 3959857203) (lf 118761685827734) (lf 17181909224) (lf 109961363914776))))) (node (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 3959840803) (lf 48934106603593) (lf 208915598770268)) (node (node (lf 83417800140907063963435012) (lf 119860995244116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1135011022429847708) (lf 121510733455565) (lf 3195163)) (node (lf 12684861595) (lf 118211393151171) (lf 9445746397716005191840) (lf 3457381)) (node (lf 1400875) (lf 6375989323) (lf 16040943819) (lf 15301640197))) (node (node (node (lf 319495) (lf 15704342568) (lf 319495) (lf 319495)) (lf 3691421737) (lf 119311441764505) (lf 210015244632126)) (node (node (lf 47832447000599) (lf 123159932829786) (lf 47832447000599) (lf 47832447000599)) (lf 139650795946142) (lf 53332690034719) (lf 3522881)) (node (lf 10671579287) (lf 128107668906181) (lf 1603338648727093284) (lf 3482023)) (node (lf 1417261) (lf 53331750395977) (lf 139104127639781) (lf 1105960))) (node (node (node (lf 1302663) (lf 139650057355316) (lf 1302663) (lf 1302663)) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 141304291852512)) (node (node (lf 972861642219094152) (lf 139653278580836) (lf 972861642219094152) (lf 972861642219094152)) (lf 46734143692867) (lf 123710025162959) (lf 3260747)) (node (lf 1335331) (lf 129206509478091) (lf 15638257863) (lf 3219847)) (node (lf 8707709976289488486564) (lf 6107586579) (lf 7449927727) (lf 16644104312))) (node (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 68723570860085) (lf 68725718605909) (lf 3178765)) (node (lf 120409073901723) (lf 8412670170696942895236) (lf 53332690051153) (lf 3391835)) (node (lf 99517413499043) (lf 13758980293) (lf 8121032745) (lf 1089553)) (node (lf 8781505959783715651750) (lf 1761367) (lf 7449944145) (lf 15033573472)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 33538661720085) (lf 66526963769431) (lf 1711436585126035516)) (node (node (lf 117108525670547) (lf 128657088397396) (lf 117108525670547) (lf 117108525670547)) (lf 8523341883) (lf 139103053766813) (lf 3277089)) (node (lf 14832378013) (lf 8486466157489704943750) (lf 1925349) (lf 3424615)) (node (lf 58827831861283) (lf 14027448523) (lf 1941613) (lf 15704342533))) (node (node (node (lf 1368199) (lf 12080037940) (lf 1368199) (lf 1368199)) (lf 991287) (lf 136903762043033) (lf 1720444884026638398)) (node (node (lf 87421443301523) (lf 138553095848026) (lf 87421443301523) (lf 87421443301523)) (lf 1441185969645944864) (lf 69825498701903) (lf 3227973)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 15638241445) (lf 3424627)) (node (lf 4094042157) (lf 101553310987325458780586000) (lf 139104127590573) (lf 1105974))) (node (node (node (lf 1695903) (lf 14362001462) (lf 1695903) (lf 1695903)) (lf 105016045559963) (lf 121510733373595) (lf 3195139)) (node (node (lf 50029859676187) (lf 139653412798566) (lf 50029859676187) (lf 50029859676187)) (lf 55530505183301) (lf 140202699612375) (lf 3342673)) (node (lf 3422871587) (lf 129207314800843) (lf 7047274597) (lf 3441021)) (node (lf 4228259887) (lf 12544182333624451366932) (lf 69826438291535) (lf 17046757502))) (node (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 8389107757) (lf 53332555767885) (lf 3293453)) (node (lf 2214830107) (lf 47834058006599) (lf 12986944728738600517664) (lf 3342685)) (node (lf 1026919682161262724) (lf 14832771277) (lf 136904835915977) (lf 1089576)) (node (lf 401455) (lf 12617996333166656897046) (lf 1657384043480219696) (lf 16643981329)))) (node (node (node (node (lf 172037) (lf 12482723880) (lf 172037) (lf 172037)) (lf 12148048020) (lf 53332287332425) (lf 141304224522429)) (node (node (lf 117110136348821) (lf 119861129461846) (lf 117110136348821) (lf 117110136348821)) (lf 69823216705583) (lf 139103053717661) (lf 3162411)) (node (lf 1302559) (lf 48933703852101) (lf 1892547) (lf 3391851)) (node (lf 129205167038635) (lf 14966972619) (lf 68726792478821) (lf 16912449541))) (node (node (node (lf 684626317392527492) (lf 117659824472116) (lf 684626317392527492) (lf 684626317392527492)) (lf 434201) (lf 136903762026649) (lf 140754603065534)) (node (node (lf 711652314142883974) (lf 128657893703776) (lf 711652314142883974) (lf 711652314142883974)) (lf 5033746499) (lf 69825364451359) (lf 3342663)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 130307497435301) (lf 3252619)) (node (lf 11611234469) (lf 1008921229322158224) (lf 1135037413527748780) (lf 14362001415))) (node (node (node (lf 270353) (lf 15435874358) (lf 270353) (lf 270353)) (lf 104466222637210) (lf 999920078253801626) (lf 3326211)) (node (node (lf 50031738707987) (lf 138555109113976) (lf 50031738707987) (lf 50031738707987)) (lf 97926681079912863791333380) (lf 140202699579599) (lf 3473749)) (node (lf 1400995) (lf 1679437) (lf 7047274569) (lf 3359103)) (node (lf 7449468967) (lf 121510599237781) (lf 140203773485231) (lf 12080021521))) (node (node (node (lf 10403094675) (lf 119860189937736) (lf 10403094675) (lf 10403094675)) (lf 139100906021045) (lf 68725718556749) (lf 3244303)) (node (lf 4093911069) (lf 56630687883331) (lf 141302345490649) (lf 3408225)) (node (lf 56628540153895) (lf 15906611405) (lf 1117020816129425608) (lf 1089590)) (node (lf 11879694480) (lf 122610110881943) (lf 206716307046488) (lf 98966247473176)))) (node (node (node (node (lf 1220741) (lf 14630469672) (lf 1220741) (lf 1220741)) (lf 3691307031) (lf 53332287234073) (lf 139104060407996)) (node (node (lf 7822230220957885309060) (lf 128657222615126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 140200551866527) (lf 1826911) (lf 3391803)) (node (lf 10805829787) (lf 99135754527527676485861384) (lf 1053968771944300706) (lf 3375473)) (node (lf 837765199746654370) (lf 16040845519) (lf 7315693613) (lf 1105937))) (node (node (node (lf 1679517) (lf 126455917625396) (lf 1679517) (lf 1679517)) (lf 991273) (lf 8265118743802991411352) (lf 141304358969569)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (lf 13624729795) (lf 123710025195735) (lf 3490121)) (node (lf 87046200935750735069642768) (lf 58829979607107) (lf 1612349146718330918) (lf 3449251)) (node (lf 12685025453) (lf 5704933395) (lf 7449960527) (lf 15435874311))) (node (node (node (lf 1319057) (lf 17046683702) (lf 1319057) (lf 1319057)) (lf 1548349) (lf 53332555817045) (lf 3482023)) (node (lf 102814874558611) (lf 125908377215173) (lf 9371954918371161194654) (lf 3424599)) (node (lf 55528894275619) (lf 6241787981) (lf 8121032805) (lf 3473791)) (node (lf 12819226795) (lf 120960776315028) (lf 1144045712696983726) (lf 13422362641))) (node (node (node (lf 46731190509587) (lf 128656283091016) (lf 46731190509587) (lf 46731190509587)) (lf 139100905971869) (lf 123709890978005) (lf 3178773)) (node (lf 6241624093) (lf 98531217821735768159698950) (lf 141302345474209) (lf 3514795)) (node (lf 126455045701766) (lf 5436465223) (lf 1630363545496281162) (lf 14228168788)) (node (lf 3557187619) (lf 999917878962077846) (lf 17181909208) (lf 116558433779736))))) (node (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 3959840787) (lf 66526426882133) (lf 208915598770236)) (node (node (lf 99516071190675) (lf 123159530176596) (lf 99516071190675) (lf 99516071190675)) (lf 1135011022027194524) (lf 139103053766869) (lf 3244315)) (node (lf 14832345243) (lf 7896134315035445444742) (lf 9445746397716005126304) (lf 3506533)) (node (lf 58827026571307) (lf 7449731147) (lf 16040943787) (lf 15301910628))) (node (node (node (lf 581639) (lf 16643981352) (lf 581639) (lf 581639)) (lf 3691421721) (lf 136904298930391) (lf 210015244501054)) (node (node (lf 47830836371475) (lf 125358956118106) (lf 47830836371475) (lf 47830836371475)) (lf 1144019321196232862) (lf 53332690001999) (lf 3547567)) (node (lf 12819095707) (lf 128106595131529) (lf 1603340847750348836) (lf 3506545)) (node (lf 3288703019) (lf 5436448841) (lf 139104127639757) (lf 12080021511))) (node (node (node (lf 1433735) (lf 12482723894) (lf 1433735) (lf 1433735)) (lf 11584834534455804051482) (lf 12765561280206010400794) (lf 141304157634784)) (node (node (lf 972865490711134344) (lf 128658296356966) (lf 972865490711134344) (lf 972865490711134344)) (lf 55530236715075) (lf 123710025162911) (lf 3342667)) (node (lf 2617548835) (lf 120410282221763) (lf 131407277777095) (lf 3375485)) (node (lf 1433647) (lf 1744981) (lf 8523735119) (lf 16912449543))) (node (node (node (lf 1812111379) (lf 125356808634426) (lf 1812111379) (lf 1812111379)) (lf 68723570860077) (lf 51133398294557) (lf 3195149)) (node (lf 120409073868947) (lf 8412670172895966150788) (lf 53332690018385) (lf 3440987)) (node (lf 125906229436579) (lf 14832738507) (lf 7047028777) (lf 10200743941)) (node (lf 1450033) (lf 48934106488855) (lf 1657385143260479568) (lf 15301640209)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 103915996881045) (lf 53332287348761) (lf 1711436585126035516)) (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 8523341879) (lf 123709890928845) (lf 3178789)) (node (lf 12684861589) (lf 1646665) (lf 1876163) (lf 3457383)) (node (lf 10994520702001000833058) (lf 14966989007) (lf 7315742821) (lf 15704563818))) (node (node (node (lf 1630343) (lf 102266661453876) (lf 1630343) (lf 1630343)) (lf 3691323417) (lf 136904298930389) (lf 141304358756543)) (node (node (lf 118207768879251) (lf 139652607492186) (lf 118207768879251) (lf 118207768879251)) (lf 1597507) (lf 69825498701855) (lf 3342661)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 15906676933) (lf 3473779)) (node (lf 4094009381) (lf 123709085556937) (lf 1135037413930598604) (lf 13422362631))) (node (node (node (lf 1695919) (lf 14630469686) (lf 1695919) (lf 1695919)) (lf 103916399583387) (lf 122610245001371) (lf 3219847)) (node (node (lf 32437539397651) (lf 136355146301546) (lf 32437539397651) (lf 32437539397651)) (lf 55531042054213) (lf 122610245099679) (lf 3375445)) (node (lf 11476967587) (lf 129207314768067) (lf 57731273498697) (lf 3473789)) (node (lf 7449485359) (lf 12544200348022960848916) (lf 69826438291503) (lf 10201735192))) (node (node (node (lf 3422773267) (lf 139650460008506) (lf 3422773267) (lf 3422773267)) (lf 8389107741) (lf 68725987057749) (lf 3326221)) (node (lf 1946378261) (lf 56630151028807) (lf 12986944728738332016672) (lf 3318163)) (node (lf 1368103) (lf 15906513101) (lf 136904835899593) (lf 12080021509)) (node (lf 3288703017) (lf 12617969311018801217558) (lf 679987) (lf 16912449553)))) (node (node (node (node (lf 303109) (lf 13422362664) (lf 303109) (lf 303109)) (lf 103366241058964) (lf 66526963769429) (lf 140754468831452)) (node (node (lf 6641530511650192507012) (lf 123159664394326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 69823216705567) (lf 8265136760400524181660) (lf 3195179)) (node (lf 2214846491) (lf 99135754527527676485877828) (lf 1892515) (lf 3441003)) (node (lf 102816082649251) (lf 16040714443) (lf 59930565189709) (lf 16912523388))) (node (node (node (lf 900799099506311300) (lf 119858847760436) (lf 900799099506311300) (lf 900799099506311300)) (lf 991285) (lf 136904298930377) (lf 140754602934462)) (node (node (lf 963853893275631750) (lf 136354475212896) (lf 963853893275631750) (lf 963853893275631750)) (lf 13356277955) (lf 69825364418639) (lf 3375433)) (node (lf 6509830175) (lf 1663051) (lf 1062977070777794724) (lf 3375481)) (node (lf 12684992683) (lf 5839167571) (lf 1957999) (lf 14362402902))) (node (node (node (lf 401425) (lf 15704342582) (lf 401425) (lf 401425)) (lf 855787295844155546) (lf 120960977551514) (lf 3350935)) (node (node (lf 10404224882845128286226) (lf 139654620758136) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 117111478853827) (lf 140202699579551) (lf 3490133)) (node (lf 1351717) (lf 5167996997) (lf 7047274537) (lf 3383707)) (node (lf 7449600047) (lf 119311307415701) (lf 140203773452495) (lf 12080783412))) (node (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 139100906021037) (lf 68725718556701) (lf 3260687)) (node (lf 6241394717) (lf 56630687948871) (lf 141302345490641) (lf 3440993)) (node (lf 56628003266595) (lf 8707854109071898132676) (lf 136355080077512) (lf 13422362629)) (node (lf 11879678096) (lf 122060287959238) (lf 141303956185305) (lf 10200989720)))) (node (node (node (node (lf 1351813) (lf 15033172008) (lf 1351813) (lf 1351813)) (lf 34638307680295) (lf 123709622509781) (lf 2089087)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (lf 105015844126878) (lf 53332690034775) (lf 3440955)) (node (lf 10805829783) (lf 128106595147973) (lf 1876069) (lf 3408241)) (node (lf 1053937981860438178) (lf 8781650092566125297862) (lf 8389501005) (lf 10200743943))) (node (node (node (lf 1679533) (lf 128654940913716) (lf 1679533) (lf 1679533)) (lf 991257) (lf 1794139) (lf 141304224751841)) (node (node (lf 720660063086346376) (lf 128658162139236) (lf 720660063086346376) (lf 720660063086346376)) (lf 1630403) (lf 123710025195727) (lf 3162443)) (node (lf 725166411895472272) (lf 12175256455500821782594) (lf 1612345848116068390) (lf 3473785)) (node (lf 12684992677) (lf 6107619411) (lf 7449960495) (lf 15436144742))) (node (node (node (lf 1450129) (lf 109963645616186) (lf 1450129) (lf 1450129)) (lf 4094124085) (lf 53332555817037) (lf 3514795)) (node (lf 120409073885339) (lf 125908377247941) (lf 9371954918371161129118) (lf 3473751)) (node (lf 55528357437477) (lf 6241755205) (lf 7047258185) (lf 3506559)) (node (lf 16040452267) (lf 118761551593620) (lf 1076488969238724782) (lf 14227767313))) (node (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 851282596235411612) (lf 123709890977997) (lf 3195157)) (node (lf 85837127663781805736280084) (lf 118210990497987) (lf 141302345441441) (lf 3375461)) (node (lf 26940786663461) (lf 6376005711) (lf 1630363545496281130) (lf 14362001413)) (node (lf 3959873587) (lf 122060220711062) (lf 16712007896) (lf 117657945423896))))))
set_option maxRecDepth 524288 in
private def p1876667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16444464a79899a18e249fc93f0be927f62f3870993fa1c2253bc3bf110929d62f486070b631d2438f45af8b5e00fc2d84a738b8214f2538c561139929be01e803b0b6511ce243861b08a611440e18105123a0102151c12b025e24b2150c2a300960a8207ac74d0dee11cc30480f509d927fe4ff88f494db029420983ee945f28bc3124a6b892a124c0204a69807a00fc13f4a67875616e42aa85910bcd299620189c894c70854108810f01312986131886a934f0ee420a89a694bf08a440a472b8e5617c252ec85314b708a44104a598ffa08ec40c4a57900a08ec4104a55847608a43fb4961805a25824e5c4150772272a529c1fb03f2211a528c42307b9293e3e2805093a7041422b49b19362274c4e746718e8619c2526c2b906a5261629d89850a41292e2f889d307d5292600e802107c1291e1e487050a49251e2a682cf062e251c1e44a458ade17ea521c63b0c6529062ca8604947f07cc2f64a3d8a9a148251dc599059e28e6302896d07911b4e39e86d2946f1c1429047038e7a1c0a517ca2f0eb928d62c484589467054428e46bb8e7a1aea518c08f042528be387853a945b003403b86a49457162412d4a298b32192a513c3eb0a76289638786de93b7102c4ed4a2393b2188a510c26b0c11287e3928722943b102c50dc2f114330eac18b4a178bea265c1e44a15851a1892509c58f0a4528462e082f1130f261c31146758cea010a39dc73b0be9283e4b184ec8df71bf437d4a0d8b221812505c00d01ce1a92504c07b0425281e09d89cf09da281636c86f2940717043114a01926e1d1a4ffc5e70eab1d544fec7570e3927ee04980c893f3264430449f79322188a4fac7490de927ce2dc853a8cbf197c37d49f1811e085a4f7c1610a4527b62c3825a93d710b42fe49e9882e17d20bfc17f0bd1279e181856d08520cca4f2c4290bfd23de20b88f693c710644f0c13b09d9277e0ba853c93bb10544edc3ab09d519660ba85f10a7a196439549d98eb61c3639e870c93af1d7c36b83c88cbf26e432f872693ab002c006851c93a71b6c3a5872a921324244e149d18c7617f24e7c0a507d927360f985e893970b3c1e449c9876e0f224e3c5bb0c452716175832e93870edc1e549c19332148a4dfc4810c3525f609d897c8d4b0d4c22c46618cc21a924dec5cb0a7526ee25486228c1b0edc23783cb12da18323e9c7d304521f6a473c8e70e0526e61d585ec936f0bc429f49b58b9614f24d9c5950c0d165e2cb82d10a4126c60ff85f0935f163c2ae85208c9b1d1432646678cce010a4d6c0a507dd23f617883ab0bce1c74474c75711f9199633280388e7723a439d408181020f2a325c2cf0a411926325864893570bc41f549a9859e269e2908705079126960c4818d088a110c06880d5067a0ce447f4629851a18a235fc7430d7d0a0e15c836505cd0a06141803b05010b861b882e093470dc417349a19342205c2b088789343159c2af8820933f228c21188929337266c4cec87b0ac6208a4cdc54f0aa2205a481c48d1205266648d85f4932f251439c4995851e18924c9c605132325043a3498f931e1dca4c1c54b0ade260a4c7c2290ed52636254898b851e189a4c4c4a912d2261e49d83ea8dbb1cf436e490992120faa36cc7570db1261649b86fe930725bc3c249818aa625de178853a87030dfc1c046f1803200544bb46798de2195e02186570cf125fe132824692fb0eac277497b81ce116232dc65b07a11b46368874b0de925e615b830892ef11bc1e8497581ce096a4b9c9410dfd25264a4893292e312b4315496f8032005c292496d91ce1b4a4b5c5c10a7525a6254862692cf175c31949658c46258e4a086f292c30784028465b8da613c432d86f6920b24143aa43818702188a4afc6b90e031d2c380495d8cb61cea342c7450d09256e13a825492af006400a895692b30b7c0204957876e0f324aac2630c11254e265834d08b125462d68040929f1ce43a4c74b0e91253621185fe9297108c2fe46598cb21c2a36bc65f0dad25261e687058e0a1c9436a49478d7225163a586d092871cdc4a0c7570ea924fe49b87368d3713341ff46638cc61a6a35ec65f0d7924f617b83eb071614ea49dc6dd0e7a1d6a359c7350d6524e617b83ea926f1d5c384493586e20102499c2cf0a4924c631e892f887217f248ec367123924b621183f8831f07240c7492b8d7e1d0c35449238736248a494c5d907360142493c58f0afd24962ca857c8e271d5c389492383c60142490c5b91165247e1b48456923b0da430b491b8e021d2c39c4919815602a448b470f8e4a1c3a48bc17902f623b64768002922b01ec1e544d7853a135c31c491384aa24460978452921f039c229490d9216214232ec65d0e09242e114881e9213241436c49079072088c42849058cc61b3a481c48b008119ce13c85a88ccf19cc327c0390c9e199a480c5b90a791926324800291ff000c01c86490e86199247ec7090a7516a62d485a7008123ee1a688f989a2114247bc5530be923d6149862491e709ac30348f186060fda477c2cf10ed23b6021864d0e8a19ca475c673008523a630288e78cb61d32472c09307bd238e116823d1025238611682371059237e46f88c10a9a232246fc55d0aa622f246ec899081a22c246dc8db11ba220c206888691bb105c203889691b7223c44f8403116d) (q (ReplayFast.packedGroup 6 0x2c9634480d8895b1c3c3354381895a0e02591cb0f15a52c862e0883c963f16ec41f4b1d8c3618642d68902963712a45814b198b7622d258bc3bb077a1932584c43b16112c561db88a2962719bc37f852296230364123442b88560c0c1fd4381870213aa587c23316012c361678528957310a455c4b0b8b7622fa584c56f0bf12c1e21d8ab8960b08d43f94b03876e0fb2580c22310252bfe004800500592bf6019831c9493166c1d485e693a716a430c4473890e186c30b81c3149211cc4e985a50b560104082810f08ae0f8457dc3951499274e243861b0c2e070c524847313a6043c020891d08ae01d43d849d38386121c52483dd07c210c41b982e300820ae44e94af98d421d8257bc239101d2bd6238846d0c9d2bce1dd83bd0c910e9623683a495e30eac20e84ea8103106404042fd883a00cc33a831b063a1acc15882fc95df0eac2dd85e695db1fa43de866695d705cc0b888ec95d30e84275445f88be0e961d284ea95cf05d44da4ae5875621f2571c3ab159d2b8636883c88dcf1bec275469f8d3e1b9c4d2824492cb17044b289dc95bf2094112885695bb28144ed4adb95b6221c202887695b7100c205887095b30edc5084ad79276188a56ac82b04662112569c811045220b2568c2f1144d2b3e2b4856f10f52b362e586e50eb2188a565c5690bf52b260f989b8958f2084119883a958b0a5c14a8666958707fc5544ac190862afe1198828957b10d42fe4abb8516217255cc56d0bf1015602c805509dd2ade40e8229109d2ad616a80030d5d2ace0ff882c956320641198832955f206c1198834955b1a9c38989a50afd2aae1498aa98dca1d62553c02707060bec00186b494e711b416883c89453221c442849f110527be4708827046621024d4c8eb0d820d024d1c9a31352229425888969353128c2548894934722ec451849f115d06460c8858a871f0e3c1cc833292d70ea41d1866692431cbc11687348f9b02941f847c990ae165442947c5805e00ac1fd47c3900e299c3fd4061871e01823dfca3f0fe51eee1cc830a8f7322d423088aa8f4b1e943dbc28d0c4d1eb63d688d30b2a23123d9c5b90af91ec609480e88f5b148446247a98b2a14823d2c98b108d1e8629086a285270a4c31344dd8096138226cc4dd009a13623cec049008a13823cdc12d01751e5e49088b480b70544108403780b600da3c9ca550f1f204c11587f28f1716442cc88be8f0f0f7c08883da8f071cc420680108ef3002c3bc4781807a03a23bec54d10451de60478771842a084c0df801e8ed310c43b2c56d0bfd1d8e21887578ade17fa3a5c15f0a451d16201860c8e8715344b540118f02004239ec77d0e951cd63ba87448e671e5c3a147318f061cf2397c7930e691cb63cd87328e571e3c39847298ef21cba38dc7710e591bf63b4872a8dd31e2c39446a38f0e1c6a028c76d0df900a63b286e88037006c014401380261a8a01bc01b006d00d600d8034801300240284007800e0142002c00500a100463db80108e971ecc00847458f5a00423a1c7c900211cf63dc80108e6b1f1400847338f9a0042398c7c300211cbe3d880108e5b1ea4008472b8f420042394c7bf00211c6e3dd80108dfb1e9400846e98f3a0042023c047002101160228010805f00bc008402d805a0042014c02900211a8e3b1801080930124008402b8056004201cc6a30071000e35180028d271a8c34940438e36010a32ac71b0ca9194e38d86528d8b1c6c36246518e6a1942340c7350d011b063a286c08d2f1d1434b467f8e8a19fa34ac7430d2919de39e86768dcb1d2c39546e38e961b9234ec74b0d3919be3ab866e8d4f1d5c37140718d4e01c2350c6a70d4103fe37e80fe8dc31bf4374468b8dfa1b822f8c7330be119ee39885f08cef1cb42f8466f8e5217c2335c72f0be103fe34580fe80e319ec03840438cee010a01cc66f007119a633480388cab19ac01c40038caa000a329c6530005194632880029303153c4d449198046246248bc025122d25e62aa8a28925316e44c049238a9a29ca1dac55113dd0ece0178928827b015409e4163802e058a17cc02705f10bf601382fc85f7009c17d42d580320b52169c01905a50eb602c83ac810b005404243b18ade2792170c02f12f1008601082e0861b00844d1406180c20ed2185c02f06190c1e0178306861300bc18542e5805e0c220fbc02105c900de014803683eb01841d9409780c20ec200ec01d012d026600e80988137007404d405f80be07d209fc05f03ed017602e813e806b00a401a414380ba050a0c7c1a7031d0ba60178922816b00ac05a40b9805602e205bc02b016d02ee01580ba813b007404e414180ba05020bec02d02f90b9e01082e685c70084171416b80420ba200fc01f02d505b600f816c949b0d94526428380420a0a552c11309362a8e01f828695431d543124a9f8622179a392c34d073d1c6639287188b07160c22b47158e961c5254ec12904a92a6e0ca82528ce319c40214a998372067a377c4af0c4d19b601c86ef0cd92a5e25883bf07d52a562c886069527118444247238e461c9437c4a918e921b6a547c25d14e92a364c88a0c8c9b193400146ad8e6a1ab2355c7450d552a2e2c7888c95131d542f44a8788c21812542c0a50ff92a0e49d89ce950306d4129417982f214f253fc5cb0c4529f60cd825294f7) (ReplayFast.packedGroup 6 0x1b6a5e3c2bb178d2fd60ff84ac97e70efc5548baa97e3031c0648073017519b604983dc866b0ccc336833497df098c4234bed84ea094a5f5c58f0af92fa6423886f15ce21aa474c2150422043c4744a9f842209ce1388273008123a60e180408b9b0a6c2ea863887871814304859f04d219921e0c9370db223a41f583f10b9a0f041e18a9e97cf10f401a832e97cb104c568464b8b1e192a5f1c50d0a26214c08d885497c3108c1ed4bdf84ee18625eec5a904fa186a3edc7db000e0014004873497b7143c288873497b3006400b852897af023c04a80ea9427284c22946c586821b1434447cf8f9e001c00480050df92f561d4846d17692f4e09c847109d92f46087801c979f16e441f4a6b8fa629aa5e6c32500412cf60f886668edb0ac459e46b18eda1ac2348c76d0d211ad63b686b496eb1db45ba49518eda25424e9c76d13a525663b68958963b1db458e4aff8eda2bfa023c76d008d1e763b6879c808b1db4022402b8eda00aa024c76d009100b63b6802c8f8b1db43e2402f8eda00ba535c76d14d5298e3b68a6292071db448140418eda01022d4c76d0b5119ce3b6867297971aa416a4bc98226041c12b4bc786e60b8a5abcb570e7d2f1637e823b00a12f0e2588622978310cc0604bbf84761bf25dec36506a1068e0d181c4977716642914bb98b7a19d25dbc10701d504460888212976b12a4275474b84d6183a0acc5230e9605625d9c15f02b3056447f4997932e0f325d8c3bf093e0faa5d7c2e507fd2eb61df84b107d92eae258862697530efc24f83ec974f11bc4e44ba58ba6134431c4ba383e609ac53a4ba18812273a5cfc4650c112e761dc846507952e6e0f983ab0bd52e660f182a4972f066414d825a972b16ec3124b93823e02ea5c8c4750c092e3e1c38b8d85660cfa5c5c0ab07d90aa62b082a8971316e432c46ef852e1bba4b8c5c712e105760ae8650930f12dc4c34b87898218da5c2c49f13b507560ea81b10ccd08de11b872e8eeb027c09980be8edb1dd43b64af395e61a3c0b1477584521dd2058c0c9018a02c40a04b838b8229d25c0c5070bee140a536c67b0d1629b25bfc2f113e52dde06480c5023e05025b8c3b7135628144ee4b598da213b2575c04f053d2a7e29f80a315d52a66337874694270e5422b4935824e0a7a091c1230281107e20f83dc91db024c10947e585ea0bdc47646b584f609f402046b18c32185c13d827d12691a4623984870c36185c13b827906e60102336c2b7061506de12a81b704b5195e12a825903ba2a62314c1f30aca17aa272cb710a410fa62b085bb0a420d7653883138e021c7a154cb591425087e314875514e107f61ab82d283a72d6429041cd8fca001c002873082ff07f433b411b8b3215342e0817f0c4a046c29d870b0e1a1d243908607055217a208dc5c102fe18940e686230a9a166401381d30712046c390871f0e061c343a485230a4225bc49186050c0e0ac41af80fd035e0c4c1ae86b105f20fa410f435d86be051c355864d05a60ef410fc677043e1f62189c02716ed046e2e0817f0c460e240e980270c4a073408d854d0b32015c2f386710cae1b2435a83130a4219743a7860506ba13941d6431387120ac41ad82f909520eb20bfc5c10a9a16643ad87590eba1c0c3868749143e148c290896f124605fc302860700ae06bc0a3835f01fa19b434888f302c5074e2e0854d0b32074c311875b0eba1c0c50f8a9f0a41074e17882eb0b8215342cc849d03a6015c3f087210e062574290897906261f7c2fa87ed059b108c1fb41d38b8215342cc82cd0bd2074c4b786ff0cba25043a786250552181a166c0270b8215342cc87210e3e1c7438187491282148c290896f0c0a181c31281af059a03f40e68b778c9e2dda0e9c0270b8215342cc85e70bd20e9c18885210dfe19744a0874f0c4a181430381cd16ee03f40d6864e839b17042a6859903a6073449187090bd12df62eb863896f7049405a4b798a2a145c3954b778712046c475495987ba0f7c089895896eb001c004802a96e70fec1cc82e096e30b0c1ed4b6f896222625b6c3b908892dae2038b02930f171c176898696d316642f34b678e8e1a9c2214b658d421d4a5b1c6d70cf52d861db881896bf0c7c15b82e296bb11f41ee46798ac2284a25dc6790975284e0b08a1296b7188c4e385c1118d090e121862496b319743354b57943e179a02bc05900ae17aa14ac2950b9218924a8c5ab12a1008e013802307dd1b361d680390d992d562c7852096a70d2404b41ef83de17b25a8c2670b42181a0bfc9230b3205fc2914b4f85720d941714b4d96620f825a5c9f509e10c5e178831696772cec18b436187520d842f34b49827203ec2764b4788420f6a346c48707b904f6346813c968b10ec3ab4b438756205a5a0c2290fb12cfe16e83de967b0f041f5496b80b225aa59dc6d90d6d2ce61db83ea966f1ac417c4b3388761d92478c42911e1117e277845f026a199a3d8c7b108ad118e599845081a3118c06840f788160eac4ed80f709dd03460688444966b00cc18c4b338252115a346c0430d192cc6081807500392bd657a88ea8faf1f5c0028009000e1c6a549c46f15252cbe0ba85408dd7046c25388ea88f311e432a86ea965b001c0284b2b800e1cba594c7510df613b2593c8e70c0d019603283c307d901ae1e1806b07d9))) (q (ReplayFast.packedGroup 6 0x46c3514c9f84e6327a68cc58f03a5345e46584651151345601b80c89a27142c1fd83f90732305267ec00719f934465098a4d08ad343e4e483c9077222522e8c5d10c71343605983fe884b024c2124d0b8a92142c2bb4d0985060cba683c5170a2a1cd2682c5911745340e33c858f06b909961328c3b16cb2d941234cff88ba020264ec421193913d627a84f307b533ee67d8cfe9a031acc3344b5996b20f2a67fc12f073a078c67ec00500121cb267dc39d025e078c0034cf983e629d267bc009000a001c0084cf58a2e1454015494f929e255227fc0c5017e04040a084ff0c6533ce410823110a5111e232844699e3013c026804101d60d3402f85af038933be229845101be0d240204ced8bf617f421d857299d709dc54d4ae188ba0b3c5708c889447172c51189b499d307fc4264ce798fa0cb2672c81b04761ffa671c5d90c69338612c812701d5337e111883499bb09e413b804099b7186c30b827912a13366147884c96fb09dc53544c989922df266bc22d109933560c9825294330b3c50c48e98c6a18dc0ef839d00091f4e3e988e8953f1f4c54f4be78fa62f9a358c7d30d611a463e986908d6b1f4c35a49518fa625424e9c7d313a525663e98958963b1f4c58e44738fa611ca003c7d3000d00163e9800480131f4c00449038fa6240a1d9c7d307650ba63e982e880831f4c02045a98fa616a2339c7d30ce52ede12c8253024e2eda57fc7d315fe00140048007005e1522669c7d3091212140204cd1877e127c4d54425884a0f7a086c093021a0f72667c4070be9333628785110e5d330e3e986b519861862595c7d300122caa527c7d309a2134c5274ccb86e60dd41f042738fa609ca664c1bf198f044c1424cc58386330e0e08218998311bc5204cbf8a2a145c02840358fa615b401a4b2d8fa600245964cbd845a215265dc5b10bcd32e61cb8cb788b21a6c2288cb5820e0492659c3f9196301cc05a4caf8536094c0ef8638953b04bc54e4b3b96760fba656c7d3091e12440204cab881626aa654c62b13b214f2616c5c1185a248a653c48508ad3296147862a833b162c28d81dd03392f763e9848b091a1ad44e94a258fa62f7430b43f18e1e1d742e089ba819f05d42ad853e80fb0bc42098b7f144a0fc2038c64f0c9a01f4067807098ef176431c4125824a31da650c12f1941328e23286049943049c2294c9f81be096264ec30107ed326e026804f054932660598044992f04ac03c4b17876e101451d40ad815a01124fbc9f70c091a5e3028991131500d6195832f087600d2274c429178d09a650a89910715072621383f6835327dc52040ff88de29043a78719124e24943a386a7143e1d3438187510b2a2fec2cb85230bce17a4164814903520e8c0e4896b11d61a5c3608b170c9a063c19f80d500fa034413484e901fd3256538881099270e2c648c9910f6d323e3db882e8a9f0b3c178854f130926061db840513012ace559882e991b0d9c1a94c8b84522042644c403093e13aa643c3b7190b2a643024c83902a3206112884698ff1164228810701d131f63e9803498f700ec24d4c798b32219a63bc07701d131563e9863718aa18ca63ac82d18e708ac3fa4c718abe0b3c20a8a1898df20cc41e897910612dd63e9800516e931b656f883e9897312c41e4bcf979e20f2635c83b046a2012634c54d0a752a4e549888708ca2292633c19704a50e361b1845908a2041c1b6849a86c70e341b181f498cb0a0c22c8451020e0dc424d4c63895a27ca630c10f050d317e114882898bb100c1db854d05e20b3c1d58b3b1355316e0f185de98b31f4c0038009000a1cca62bc33106660dac1734c5582560ba2629c2350fed314611a87fe95ff1f4c57f4c4f95261812626c83d0466208a625c235100d2e262ab8b8897fb153c5fe43e98b1e0fa25ddc54d177517763e981030081176e2ed804f0bb930062af8c009867166453a4be58abe30ca5d9c01717651f9601387e48ab316e45f244118ab21042576c78915d90e9620a83a4954f0ad45534b7f8aaa2dfa612c5cb0c4907f615981fc978f0e4c612452f8a5e2f1a5bdc07716f52de62898b7898931f4c003800500121ba2622cc451059311e03d80c2988b08cc40949618fa6258257fc00715fd310e12e8a08988311bc5324a638016059c5314c3f8c7617ea61ec4a9138d2bd62e28af495df159c5774c3b84ca181a61cc5690bfd30de0a7801e986b09d430e4c33859e11bc5fd4c31828e148a617c55d0b1e2702616c9d90c5530ae2378604952312a41db846f07d62a443024b1b88062c6a614c5951366148c12e815704212a862dd8aa114e1309e251898a984b0af41724c23876e285a137c26f08ee1822610c47505960f2259ec1ed1679307e2d081f10bd10f0617883c10d6d307604c82129837028c25c83ec8e7716642ae873a8717098c303437f86fe0e2c2f34c1982ae148a60bc34f08a12f962aa8be4826b04d42764c15857e0b9249fc2bf061524a62dc858f1309246e2fa891b0a491046208893f1251304e0738258982316542914bfb8b322fea51cc5911471137e26f83f8981f04ec5074c0d88de2832605c2bb05cd192e2af864a9813039c22b4c0794ce11bc602c71f18071d245064c0187560b3c2f383130a412ffe4ec862497fb11bc1678bfb8a4219743a7860497f30aec1714bf78e02) (q (ReplayFast.packedGroup 6 0xaec0ce8b4f064a0144112828092bb246c24e88fb02da23843d8828903c60a6c0ee8d81033a039c1a48b4f04b20c9412e827307ba0234020827715822b5431387590e92181c2cc8be31287088c41d491b994205b447087b1182e243c2298451008e1a8c024824d169e187462c891b0e5a144c08d8c4892371ec4470816d121e305c0238049194200bc015832507fa33bc01d801b08a21f6c2c28633045a1cbc31e805102822fc45df48fb82da23843d882890506355460484511b0206743188cfb073a00242db849d0a9607dc39e80490f022cac31289430eb612f44ae89e903991e062b685e2833b162c128845682db14ac0b68ca1054e1ec44708781194205b447d8009000a1a8c0178b750d360b0c0ec86310c5e13040ce8325123617f4397491b801200142a58783123601440b082818fae19b45df419d969e067417141d988a2114c5a78d531a1505b63d888e10f0232840c882bb169e0d24023832507ba354c22982a1011e07640ee862f0c2e05b41404781850635540c8878108a20e74605819d807e06723c0c2830f0106460f18191033930964ec8c2492871cbc396873d0022189c4a18cce9b2f243c57584509b2b00141ca8c08966b21f441288c7113a2cd44044d9391a2216c4658ae710513646304846f152a22326c7c8d311b2224c44088cd180e22ea132c1fb04c9361e1ff83f7085a2dea6c1cd2311252c7e58f88449af322cc45a88511b0a207a140c08f011a0a040e280409a47220420288a29a3b234c44088a3119a0bc41db85b9144d2cd61788b34957f16444694a5f94be211a03ec88d1106212c438888b00fa1ff2470c52b157d097e0fd825f048d210641e8831107220fc603883290172384405823510812afe68e8abf0f6234440738aeb049a187465082c31a4636041524d238a960a6c47c800918b21cac35185950a4219743a788f30fae23b43e7823b16592bae52682b900912afe68e8ca1157e344430b8d530d1a0c945a78d7908a1257e4af8afc930b0bc44c24abf854234743d88d11024e354c57584d10c62258455f8009000a03a401e82e31a170c941ee4abf824e354c14482bb157d320e43c8853117e22f444c807d10092afe06580471a160f7421a877118ea294c55f8d231905342e1ee89d50a8a0c946854d238f160992575cd11024e11445758a4c9a3b348c1418d871a3a185c3178d831aaa0a926c6c3b7144d362e4a086269b0f360c1418d550f62361c1524d89882a225a6c3c2831aaa0adc161854b11f21f6c004800516ea31640fb873d0e561a8c34d859519ee1e8437f865d126e1cfc6678b2b0ada2cb46248d8582ea24026c1cd2305061ec422b80e71b030aec0234d7f91a61eb445188cd11021bfc49b8b7e9afb08b44254d239a460a0c6aa82a7050623e43c0c457001200143c082e69ae32314449888111b22f9445d4d238506114469182a10c5e185a6a9c0751aa5348e141845708a20a840258d71064a18bc26084cd0bfa348a6bdc3b71711348e161854b11b6348c2fa87390e021d246bb878b0a42222461588b09a47236c44788d5113e0edc6914d798c5e0a826bbc8c316aa23426bac78b0c0d35ce473838a8f5b1eb446c4d7183ee05ac00687809adb0c8c1b5816a99e3333c4464285807a00fc14242b7863e0adc0fb47b18a22146c3d88cf11942001c14d8d11049a18745268451093a0a24161851700b6152c6b64d6f84d620ea6b6cac115aa189c6b2875b0e0634f23d8ccf11942001c28887b09ad721fc46888cb1142203403e885a9ad308a4412407d814a01f23d8c51b0f62012c6b48325001634446a983dc9ad3012c007800b05c600f40748d109acf1e2c6b488c28f6314443d84d6185360a7400347b18f6233c414482c30a960a0c28d8451025e001c14d85171ace12746b08d650c4e1d6c38185210f1635a62c788d09acf187412684569acb208445e88bf10a630944ec8ae69ac70fa44634d619056236446688d310ba1eb40ba86ff126e24026afc84b1abb08a440c47b1801e002c29582e7050600f43d884509ab7189c31285c11a69356641588d9118a233443788d303e616e41318c3291af20ac11e88d69aaf205411d87f89aab04bc09384549aa7040c0744d51907a20d441c884507e235324dbc8a3119a26dc440497f83f625fa6a7cb7f0e12299a6a6c83d106a20fc5bf883099e333c46a5c04f009a0a7a4cbc9970be9352643183b710c1351e192831f07ed349e69388889a8b20a442d822f1019350e4158d4190ba08bc4074d3f917e226445e887905e226f269ec5250f5220fc0b088249a7722fc2e588bc9a7305d45114d2f9a5e21fa69bcd3711b2228425488b89a6f2b5469a811b1a5334a444c4d35916612a444d45598ab2228a699c8231a6308ec4034d2f91b2228446888b911960fc45bf47c38f862022696c81704761fea2acc88111a623342ac880e99e333c464d4d2b9176224c20188a29a47233c4478d23116d25ce4b985209a5312a44584d2788de22c2690c89f113226bc44e4cf18a221344690800b1426094412680df08a20d0c0a88cf09a4b349469387fd081e221a693c4030812200a692c897110610643ff4d2388de28e2690cd1d0686347e66e861c9a3b1154126861c88f3212442b885514ce21421d3c5c10b762de437441ad8bd2179c3038605074e03f40d684789a37) (ReplayFast.packedGroup 6 0x190c2fe4a47905608a442e44499b5e05b461d84490ad215b45a782e303ee0dc46cc83dd0a86291a61dcdaf0c7611cc62f8616948f17dc31a44498a56291c2248ac1148e14ac22482c31902152c5698a5d0b3230ea224c57313320b0c2a5844908b637b26f7c823045221526f6cbfb14b937ae11488529b3b05443b8444986460c7c192844907ba1c9428d808f00a2011c0228d9c9bd321f46c2881699032054640882e9bcf206c6f2c2291099362602882290e69291e0b68daf0586152c295830d05ce07dc14182b7064a342c5c38de51b12291c4448bfb1121291e4838de7118620a4450884302c20edc5234de79bbe1d343698a6517f62262523c403148d37965c38d891562241c2378ac09b130a146cc821295b72b6c4398d891105378e6d3888a9b5b36b44504de188de24326d3cda711952e1e31e8b86992332444aa43e7876e0f9c1e44dd792aa264450a494f8b822852203c407129e375a203c861080e218a6ebc23d1bad377e3048263144220ba6eecd0b14f20e6c1724a1b9196228445c8a1b10fd376e44884071141376630486050b2229826ebc81b199e20626c0cd9313b236026eac9d911e908c6412823110ad372e43788cd1056217458a81ff02ea372c335497b916625ec4324dd3904a374611d88089b9f16442f44dcd80ee00aa35ec6bd0e4d2aee55d886e9b971c3c4db4dc990da219423788609b8f0a344344dc59376219258acb1511250a4e14986229b8712a44314ab389862acc2294dc1961e1c6a6dfc34d097e11426dec7f71b7708a43f94db99136273c4034db797121fca208c84910aa215c208884c845b08b43ed43179092214442683ab062d36d642489ab10a90c5e424831710a936ce4458883110e32ac4384db180aa1f8a6d7c8e319f536b644b846f110536ae0f988209b5301cc0154da788de22ca68dc86711ea214a149c5c110d20a4c42a4cfd800a316462480071a3633f26d2c59909c907660ec83dc8bc7012c2f14c3b8a42239c61d4b938236214a224c4491a222e4c1ee4da3872e29326d0c28f108d367e1fd80730f892ace0718ab29b3b08a43ed4d9b93b228526ccc4511726115a11bc2370e35076622981d900ea2ace28d8044847f1bf411f872e94a7294c55948e1913a22d44708968972704a46a9477981921de45c980c48f5b231446988d90f5a239c5204d8190da232c468885b0b9623d23e4c8530f9214820d0c17d034207925e0c28d10cd28ce5a782e306e211424bdc5cb14292386146886a9017121c1864781800a03a2322c47d0619112622881d9009a29321fec3fd0c122904530416d857605b20e2c1c505bb17042dd88c6838b18943ae8a1f0bd5064625f839e82db14ac0e2816d06e20b740c8845b05122d7c17382e308fa12241ec848719a60c9c191856d032a191428d878108921134166825904ba09cc5608ad513f2356a3c0c58b03c61e041ce897b0091191614d829d0e4a05040028b75165a2f0411d87ce838b14ac0b6837105ba064422d82c30a960b9c17183d9090e334c2b68d67101623840e28ac1066e25743a5864492bb1d343a787030e32148445f87b3117923866b3828911c22b020e2c29b00be28cc28e81931ac20714268824d08b10b7615d82dc9237246c4ae8889111e26bc446495d923634844ae840716aa233a6b1c71f0bd133ee413822910b10b760b68371032233ec1ec8cd305ba27bc139819d036a059412c80e501ce011c15246318a3618c2405c27304250b760c8816d179a33ec14e880b05ba00dc23e848902820f641b885331ac5089e421885b044e2032405c16d19f611f40c88489053a050466983d9179a0dc417183271ac6202c0df82129ac70674405472589a2174c392480b8192202a685c4cd07ed33ee0b68c5f8a560c32611c59110ad2e8e2dc8ba297c7211c41782270ff1101e1db8406979b0f4c5e64af790562bdc4224a178c4e27a64b189dc91bb120c02046b1961e20c2322ca0d107d18be468887f11422dfc46541918a560642206c6450d6227ba203c407142d0a060ff8b88832310340b6828108920644097829e854f12a44fb428182da1034140862f05ae0f641938325054e122423e851b11ba04ac093863091bb050414f80c90322011c05c844d00f118c603c80448c5f0a0c186800d0c610ff64aa886685030dc40b58b4f05c6122422c800d05010a9e0b6837116be0a9c26683fc854f10340b6862f025e11240c882a68c5f05b41b88b5f07fb0ff419283f687fb0dc40b58b4f09120f4c1fe440d881a0a821fec3fd024a1162206c16d13d2121c1e9847d08b60b0c2a588dd0c5e17f4206499998be216a206c4cd08191e0e0048007000a1cac35187830b2a266429048dd82da237400682b90c612376611816d06e20b8c5f1829e881b359c5df87b10e7217d446e85210cba1d3c30288b9081a22823d8cd670f6118c63188458984701340938a4d08b12f8e0b689e9090e122423e804f0096078c526845901d218cc4ea856d0c8d2efe4608bfb11a927a60b68371181525764448c231181246e383865d0dae1cfc2fa888f1392227a47dc8231ac622f2470c6050e9a1d1c38189410f5a148469d86248f631c043a486051aed18c60838281824e03a20b6c52b02d90676139821682db05b4650895d054905b647d8ca102da246c4ae8d9511c21ec431884d10fb6)))) (q (q (ReplayFast.packedGroup 6 0x215a014cd831a39004e0ec816f0586152c227801304ba00a42288d970f9a0cdc28b82770a56359c560895d1ae900a6009844f056e07640b7816d093a2bec604845708c6037c127802904ee185c31d85f70c7e14ac0918a2b0a2e054c2ed809b0996001c09f81e4813709dc02082c30a9602ec1f881f701360c9c0628d251a662b5416e84c91abe379c1db86230eb61c0c36e870d0cee1484581853d0442163c42b43f185861a3416c8bd117e200c40d683f1119a22cc44d887b05060eac2058d8b0d6e0c721f8c3f11102228c46282f112510fc616e86230eb61c0c3868b551a7d06b646388d310fa227445a82dd07e225da014c1d90026113c57d8457049e037c231825d056e05bc0b680290a2e06b426880070a56054c2ba8aa305cd15d66b3825d0586152c2b982d9008206f40f28ac10b6e35d43a687030e1a14841e0c8d70f92277c41041ad83b20adc009844f02de09740148517093a0b0c2a5852b11f60b74311875b0eb21c0c3a48d751aed00a657d8c090586152c395871b0e6600a46ba859111ce1e82009c44f056e07640b7816d0c3a004c6cb8cd50f99004e1618afb1812118c00984d1035a319c00341ad8a961cac38d87330b2200a43d0865d0e9e23ca014c72b0b22152c2b486e917460142009c01302aa094a009cafb18121274161854b087e1cac00980290e661cb42dd85910aea2acc3d0856d07821974380872900a20f1c3a7871f15de06b22bacc090e5a152c2b486e900a234e439a444f83b205b4227890f08a215d449085850c71248628d852b1465113e22782b703b2146c490827904ee185c020863b0bee18fc1b28c0914571f143ce492183b2146c227825d0586152c51589210e6614343518599164e1482515c1d90a3614ac51b816d14560762227c1d902da18742278a9b19dd113e0b681d914fa05bc22789211b81113e0b681d914fa14ac2278a37981228ce2898ab2889f113c12a4a2b889e28aa490c4d301ce2e5c6ca48fb918a234c6f988d891af232c69e88bc8f9b1144229836501be010239dc28f10ad15d60ec8cef04ee18722b8c7d704461f6a272c9c70b762a221f4c1f917110f5e6cf888a878315a42b681f6856f05bc4f74283851e21520cdc26b152906460cd825a82df07640b6816f03220dc41ec8cd3047f09cc540819c832305bc0ec8191047e0c941eb82e3042a00fc6f8423f850607640b7823f032230d4161854b07ba19b404782b70ada145c02887290d461ccc39886fd0b320eac20e895f0f410ade0b783dd011e19b414181d9032205b415b8b4f05c628cc65383e909ca0f043ce44e589960b945bd83fa87830b0c0ec816f186a0644141866d02da0f7415b8a33093a0fa428d854b1a860554129825d0992379c1e08df31052232c69c885a878321f445a8809083a1fac3e0887d118e1e34404882507822cd2264c853051e35921f4c49d07ba023c3368c350a9637741f487290d461ccc39886e90dfa004439a841d05e21f3436d87011b490fa661a854b0a3605541298d6b1ace097464184e50cba1d3c6ba42b7812a064416c82730082094c0c981950a390a0e0ec816f047e06440b682c3085e2d745c3808f0506145c0288b790d460fa4396428382de08fc2178b5d011e02540b68b8703b2064461a857305b209cc0208cd5156508fe0ec816f047e0c941eb8283169e30242ba851712410a0e29982df033908fe0b783dd011e19b40ec816d0506145c11f4283832215d41ee808f012a19b416c82730082094c0c9823e832314cc16f8a9e82df07640b78371061a09cc299821082df05bc192852b03ed05be0ec816d0506302461a82c30a9614ac17381f71ada0adc01f84c90ada05bc2b88ab31a1606422b8c51b11ae09746b385710a421974380874f0e3e1cec41488cb11a216e453848d784a6053c108473b9366183c397c90d08de22322b8cd67117a230c41088bf1a4e16e40f987b11ac5064639e86a30e661cc40088599080628dc5d3416f981230d45c38dbf1566146c2ed819119fa065c129825d151e04fc16e88fb03ca05bc29e89990e161d246ba44c98a5607640b68283181230d42b884c90a2e1cbc39e86a30e661cc420b846f0e751326295857103b230d40b682831812152c28984c90586235c28b80510e560fa435144c985ce00fc2644df38f52239c4d945718a5615c26dfc0e5098611526cfcda7147136761148856951f2364466882b11a62afc2eec5b919f1132660484c1099211542e8863918ee03942db8007165a3164395819f03e6164454782528823104442c428386ca0a0c139853304a609540ce80e70bba06540c98aea83b32c8c0ec852b1016187435a83651b32367410a41d98a5636bc6f981d9164615b45a78d9f05c5137602784dc83b314ac0ec85729b3f0dc4142821307ae36641ee4ab3808e01240228cfc83b32c8c2248ab31b5e14ac0ec845b13320b0c2a5864319da2fec52b431f8236219a0ecc3251be60f745268df3064a0f74047831f156614ac22481d91b7e146c6cf4dbf8a361e72559cdaf1be614ac322842f16ba2acc2b68b4f1b312ace5918daf1be610bc5ae808f0a5619142248a4d156636fc28d804719f937ce591852b05ce00fc14282111be3054400f4d1d9a3a224a6f6ca01141936065878c749903360446c4a4d9b323444526804d1aa5317e6b488569877) (q (ReplayFast.packedGroup 6 0xac1904d6390a2212c41680810fed351e14283528bbf013402585de99730e6c65c4a2d80ee28b422c836708a514b629682109a7f1af46d68de316fe32da69ec2f71a730bd448c4d37824204ac0634d1d8c0a18241318c78990721b44488c83114133e61ba845099e30a74224804499df0d9c22c4b8f88a60f840938d529483114c6a983e0835f1c043a48715035d1ea60b2821080a71fa402987dc8b2b001c00486a2835f29043d489b30b2a304400c835f04ba03f40d782530cca061435f857f171e160264fcc9f10f10c96225832499ab00341a94cc5834605aa65bc72f11a1327e45e888902de22623c0c88b110625dc43846a58f0200243524c978716219a641c3b70cde31ee0ff885a87fb0ff46e48d270e5e16541c54c678a36011a51ac0e7146a304a282c03b0a0930de43f86bd175d30a62668632981722846d6895510c52f7614e8d610012001439e4bcd815e00aa0e5c70f143e171429e81cb0bd12efe243861b0c2e09d435a837306d236641f04b258b521234588c6730c3525ee0ca8c12929f0d2466e458381be160c5ae47e19b8625ea376c1f506591a265ee8a248ca73314669447b80721bb423d43bb929e21b2084c1090216084a1d7c47f075e1402106c11b1121073608d88a08293077412a408380120732034c277032a0962021c6250eb61d6438186d30e1a1a7429283d1079214f403485ef0776010c0a38653041a020c3448b1080b321cc254887680a7016402987e105e20c6a021c5ef077a2bcc0a381490a7a18842e78249048a010c0788b24975f255442f4ba38e7a11bc3984b8d8892325c0024b5d993e01025aac0e70892254c12d8b35899e06640024b2b99a633ba57ec00516591f8e1be853a8fbf1ad430e44179b621f7c20b87e282e705cc2e7853c804b009c012853e95df06d461b45a385a2168c2904a8f870a2e32540c7010e9230a2080c10100b9113638a8749148211344924a67811e0f82519c4c308a526d638c875c932711dc23a86649237098c67c44338866239225dc7e10f6a12ea1c4ccf111390dfe1bf83890e421c344de432187fe0c841fc45318f62334c5a64505812a14120c9c5310325245e31386230b820a0a46eca1f14cd0a662dc8a0d13ee32143a6874f0e8e0eec1de870d143e25044da837f0c4a0a6448b47b199a6114a35ec64110fd19161a98c088c8321c42378876846f08dc47c456b84ee240a2a3c275042114ce61a8169120514ae4c986248a0b334c1f0416b81ce05ac487444f88a6114406f83470081113622d833708a11126073890f036e095422c8cd3081a044c1b3849a8653141c1948504881b11fc46e440780122dd45d7419d82d20672192c1b719a508de1a5804883b30d2c00441a3807e31ea0b6c05f07fd05ae22c836704e6048e12a825903ba067a083c169153d017e28785110055004e00983710326017c2b4856d17f1030635e8afc80bf064c060801306e2116c0b682c30a96041c2e881230902121c02f816b1a8e236c48d405f820e03040b681930c6e048c0098615090e240c2e886391b46175c63b85330ad6008402f800f023a068a091c16d0326030408385d10c72368c2eb85470c6e31dc009845b0a56048c65b81d908fa191a0ecc54b0586101c5df412386e20b0c2a58a0b023a2f3432283f708b203942248c58823b00240728458820f004c08384810819041e060801306e214ac09181d9001a0ae422c810701d204742278d6d02d6319419286410a11048e009816d0246334c11b844d036d08de09181930182004c1b8816d19a60f6411f845901ce0aec28b82368327064c091c01306e2048a392c28d10c117361468aba8a3b206c44d89df1099101e2038a3287a7221c1d588708783221c40f88b51af62142191c81902ea212a0c9c3d30a562a3c060801306e214ac5af83d302da18e42db848719a60f6422d82c30a9608fc5fc832305ae06dc2e68d670a3a064c129825d1582183c3a687030e1a34f41e045cd81ca039c2e68725165a08cc3eb4783844611e21e9c3d3057607621e9cdaf0182004c1b8852b16be0b3423e848719a60f6422d816d0586152c11f83d30f5a1ec43ac8d3716b50f4e28c83d288931e0c59543d3890e334c28d81b701ce2aca060cdaf00260dc406083d30ade302a1e9c0c100260dc4295816a8183004c24383d31b5e030426684bd187503066d7801315020304481863b0c3209dc15d84488f37206444688891a0620ca244c87d116a231c5b8888c8183004c1b880c1024714ac60540c1950205b46d78b87002612741b8845b0586152c1e9848907b214ac59a856d0a260b8c01b8d67001a048c3cd80c114ae1484383865d0df61d3c3028aee966b2a04295801319a605b422581b7151f112416b85729503004c547890305762a02547c01306e214ac6058a8f002636bc1e98c3a95df22e443f89db11412a06009844b02da2a02547c52b00260aec3224a81836e076253ec817146f08a44244a339bb623524aec6fb13b5004e15d8012925321946038860924329c441445759ace15d247dc39d0bc1239e428846f109515d6468887f1122230c2ba88b891af1c0c38685211a7d1f362c88c5e8813101420487fa8f9311bc4aa47a185e210146c645778b1e15d62dd8c00889f0b5c2bb43f1938e026a15bc98b10a507de0da821082df0edc4d5409b9316) (ReplayFast.packedGroup 6 0x1b60368dee828f18fc24089bf0c2e1ad41b48cf880b30824344863f15b6016443c88c51a52222456c889880b32b6c02c88a311022c5444988bb10ba0b3c17883ab14322cec35b8937043a26da02cc5c100a6218c6ca885e80a7170456d8a150eb61c0c35d86dd0e1a014c01287810a7614f44b7814700b221cc4248d3d1605051e35d8703059e24cc18b85210362051c0ff8af30ced02ce2548c5c80db36bc05f857301660ebc0368321085232d41fb82bd07260d4c01e848b024a114a1d7c63f086e26fc1d786b48be3218c4378867102a219443584a90bc707cc2c784e4816736bc05f80b30d1218fc036ca5f121a05c46f5806d148e37942e084a9043d05c64158b61102617045618a1480db37ac6f2854b0b3a166c114885d10961dcc3ec87ab0b820a3450a84a9076e100c6548a270eb61d7c0b882f50dba19dc37d8b1b00da2f4c47f40bf817e37ba2d1c229104508e6582822504721fda2c2ca7b1b6102fe05f8b228aeb0014351417d82fa363c2ba811b1a4d141616781d28977114c2288bc71b0d12b66b988c481f71e543f788c310fe228424280fa82fb359c6c785750c0a05f43a788791162237445f44858b822362219c5c111890f5602685e2837731bc41d40e986ea16d205fcdaf017e03a40c983d5086602fc66980e90326143424285110a0a12b4047850f037505ee386817b0a390f5607480bf032614441ea8a671482143c02243d59b5e02fc0748193037a334c25683d5187512b60b4821488670f6c5c785f70c6d06ee0228049008e1a92074c0bf078e36bc2a5843f0ae60c3c21881bb097616bc0098505037a10cc1ed83df18fa116c242808f0b0a0974074805b09590dfe1bf863681d303a40fa893f065916166b389990c161d343a7870d143e1c646bc8c5f14ba2fec4f987b30b722924159838303fa24ac19f44bb8a3612ec00982d905ae0c9c2da81c303821de44f88bc48977146c21881bd08660f6c1ef8c7d090a023c28c84ad805e012437643ef9a362312194c2dd0b72234a121c1c10fa506f623e842f07b502fe4cc82431b5e06f42b78585065202fc5c3863d06ff18cc6a58c5a865336bc69d85f7197102fe6d7856f0a9602fa14bc88d052e21c214cc229103502fe01b80bf0b72164414c885f1236205a14cc591052e301c6e08864852f221c6a78882817f2b6c43e888d113a298465b88b5076e0bc46c88ae50e9a1d4436986dd0df6270c1f784f100f6027c09980bf1af5090e2a585851902090c2c28daf037a15bc2a58a4705ba0a5c0e482eb18be16444f9870f0e1a1d743908a151b050a5e14b87770fba21c442f887d0c8221242c881ff05310a5e16e82971252164416e8329180e21446ea8d788653212c1e989fe852f21ac65b8dd6848726642c28daf037a15bc2a5843f0652372c1218bf510e5090e16e824310d620545f485910e1a1c840ec424385ba138c3e68243113a14744ec82968487090c62f43299b1e0b740d685910652367c2568243180e220a14bc6230c4a0a541bf82970975090e5bf870b0e1e1d2438a875d152a090c2bf45858a1a06f2194c0590c8227da0f2c70d12ee220a0dec329037736bc2b9842906420fdc65a830105fe06ec28d8d4700b506ee6d4877082fb046c6c7413f859e2202059c5731b5e10a41fb82ff06020c8428d8cb5016605f46d485850b120a840f2813f037606f410b43298652266207dc3b7059e10144bb89850e1616742cd80fa8653168c19485af1ace004c673831f1ab223142f8826899cf36bc5c3863d0c66177c62d82e9072215cc676843719cd35ce4498881059e35fa6acc3290a96046c6ac432986522972619c5991ae61ddc3d787dd10e62124038826303e230ca6b9c5991ae625e2284c59910c21e04500838a8653168c6d7854b0ae610dc57a8b870c7a18cc2db85d5053e0484194850908b60e846e14dc58e12277a6e1c599197732ec3024db19236206218fc31f10dd2bd608d8a46943722e44508403076e1fbc3e3879510fe0b3c17883ab18ba286c4a384a709561ae435b8701126e24cc290897703622bd22d1c5a313312ff65fe8db1190d370640f87971235165600285949b6307fc4244da5912e21cc44186eb8b322ff22d1ca5f14ba15cc6d7854b1abe1664131838b1b1a1d343a887530e061bec33089830b46379c0acc7030a420b243868025076e19dc0ff8207040a1f64409885102b219340f9840317a604e437582ac951b22fc4588d2711322a3461e4779812610d43bc4a6d83fe29b26d1c68b0cf525261678213042201ec0ab894893130bc44c444ad903e225c443885105e20edc2564b6196c2206a69dcd3b07f1367e4318d9592ee1c3c3ae8dc481f725144e480fb079934ee1fb8bc719692fd640b887d10e2217c42483b717ea2b9a2f8cd3b1189172e44685cb112505ee386897714f901c60ff83b70cd617c40e9870f05a20b2429d853d02f20bdc0bd891900e223aa65cc633197218da23dc5ab0916185a07dc0fb08f512b60ff84ad019d32e665c8c5a996b114465a84588d271a4c0b14c8788de321a5b2c1ff04c60e2c1458b649b1b07b42e28c329b0721a443585b903b3273440a41a1801e06840ec4d7b916a04ec4044d77985e219a6b6c5b911350d2e537861c81d30134006834b01d211626b2c1bf020a0102059c3211aca02cc5ba4d658a32))) (q (ReplayFast.packedGroup 6 0x1fc445d8d2b0a1a23142a682390c822204238846d05e231741678a19094e12ac35c86b70e0224dc4998521136e07544bb423980da1a843c18d4280e301b43c981c500e1063645e888b031722cc46387f510f505ee1468a1515f2097a038c78300e2045411c863f148e0b740bd88690f121ef43f4888b1166226c6e38d35118e215450a8403076e07fc3ad87590ebe1b7434e86fb16360fac5ea8bd3015602a422980cb048e0924130818b031a19a457682f30ca105ee3c98981168a04543c182390c7e291c142817a930301b408a8783047218fc4c0879289d30fe427483fe8f3f08ac6dd45f19b72215218fc3690b6501c608a82390c7e1e0c03689030c2a2c8c03881c50f3e0c7c2f88868863f291c16e8a150eb6357c4c0889b10aa0edc18f4981948e1a84105c17b0a9a082a038cb230472045430a890300e21e7e0b4821080e32c8c11c81151206116c31f878300e2297c52382dd142a1d6c381870d1abe34cc4c0879f082a10643e988048f3f28543ad870d0e06260450a875f0df61d6438a875b0e1a08240d289150f3d260645888b50c961f4a48ac13b047613c41d588210fa71d0c17583f7085229f23cfc7030fee1d9c3cf8809100a07fc114858f124e153433b87d30a4501c622d863f00e2355c16e8d25122a33944a3ca150ebe1bec3ad870d0dba06c41db84a916362ed402a84ed07d6263c1d1813b127f201c3fb88050a9a34e429e49159a4a221c44187fd111a12a46078c3c80e318fc6928903034a23144518893119a21bc3cc87cb0fe2203c46988bb162a0ca42a6858f10ba01c425589b08c83190444941c5885a17fa0e1c481028e26fc30b81c3038a09fa320c8c51146233445d8b150c8222022f8c8670a9a17c23fac58f18011e0e08a806d187d07ee5428882822b01b40fd8115084e17fa142c5550aae205a08ac11503f601b42ff842d050904560fd806d0bfe10b411381fb022a01b42ff842d076212ec22d850d1bbe1d3c50f878318e907962e0855503c907ee03681fb0f2610e42ff41018a0e040422a47d78fea202468287f28f03088c63941fb933237bc6af81fb022a14344868c5f180e29f2350c43b0bfd142632185fa83f704540fd8b451aad07ee08a87571abe10ec14281fa886708a45964285850a114c22c81a306ce126c663811087771f3c11a87d683f707ec145823518e90a2e14587f683f70eec5298263048e032c0fd43bb8d421d4c6ef846f11ce08ac40141fb88a6116c6ef874d0da631d462883b70446358a08ac1fb022a0eec10681c905d6230c465886d11b212146cd87428777045444888a1076e232c436843311b21e041dd443383f601b41bfc63d0bf5083621383f9039218f462a4115822a07ec213837e822b07ec1068115113210cc429843904562012219c3b7117a219c0fd85090c7a23142198bc10c4a1d6c429831f83fe19da08ac20d03f601b408a886918f20c7c431863d0c6616dc2a7885f086e21a418f863d0c0104561068915022a21ec2cc855f12570b3c1c589298e9a1bae3818520822b07ec4948915041a07ec03681150872180208ac11b0a9a1bac5c386330b6e078c6198115053d24566f781fb122a24a631e8af4922b07ec21b850980da1802106c1fb00da21844458889041a15342cc889304c618f431986070b6e1d343a785090e061c3450f84370a4214ec2f382c3105f0bac1d0832a8fab047c02e46eb962a2204451880f10ba0bc453641fb83f6230c448806d0bfe3514465854d085a10ec50d41fb94ba243403685ff080207ec216843b1abe11bc375889b162e21ea375c46f1b4a0edc320859917fa217a0fdcd3314b201b40fd89e50dd62f943d3c22b10911bae5f287fa83f729642378d1d0e9a1b4c38181fb00da17fc20086eb0bde0f2c03d821502ae2eea375ca5908de34743a68677076e33920fdc06d03f6279469d842d189607ec03689e51a7610b455886eb0edf20e411a88028dd731ac237876f0e9a1bac5d7476f8e0606ec11a89790ff507ee48681fb1899082e2aa887883f701b4558846f1bbe1d4437d874d0e1a1b743698703122a17bc0fd886310ce20bc2018bbb04160f2a0fdc5ef08de098c0fd8205040e20ec3b787a70faa06ec41a85ff0a9a10ec2018ba71b1a24f43fa82c90276193427684ab11d524562378ddf0e9a19dc1db8aae91ff22e445888b3023622ea46ec20d11111f8611588508fa7063457942858132084c10a82851ac91f360df80408f031d6c63d8676813301d408180988eeb07fc42846ed84562152352c91504250dfe03685fe847301b42fd40bf8ab62082036cdaf017e01b423984870bee0f7422983db0206004c2d48a4c80db36bc11c806d017e18ec286837e8c830bc41d58946872720f4419883b106a26044184239872636bc2b9864115a610ec11c4641817e36bc4e8806c8c17226441a881b1a062272296c83b0b1e20fa1d7cc9510750e4e05f8daf00da18ec344837e835b122c48186b503821862036cdaf017e01b40d6863f090226fc30b8951038b041422941ad817e36bc036856f035a34ec2fb821d164506b62b7854b0a1a291c0bd8283104622cc57181f3038905ee16e81ad02f61d6c1f88a150fc10c8610e86150a59087658e847b0d6906c652a881e80631b4c35d86dd0df60f34018831c80db01b45914031963613bc03d80310ee9) (q (ReplayFast.packedGroup 6 0x100c0b485f300aa039c0b58123093a134c12e820f00f2027c05c8b03168a1b6c36f87490e1e18bc69f86088c1b243448a860d10fe1f4c468493f8e8a216a499c5b90b22122214bc88b052e224248ac745119524461db846f140d033e17880ce888f14342f980551646065c223461183e61392299c8d911a621744158abf02ee12262ab831d0e122732223c4890c86111a244c64316122b6c6978d8f09120a5c445448985ba1224459885110ee0a3c1788555145d122616e89bb095211bc3ac8c03091108761398a9f042605a40488040832f087413a847b0a1a065c30885330421065e13a8c3512a216ac2d680df16ba256c32b819712220a9247cc1b7033d239e2c8850d11692376269829d0c6d1fde5a5874a8fb322442c8850d111911ee31d8b1d076b11ec66e435d86ba0ed23e9c5b907562dfc2aa89fc8ad7185c2b586188f931e740738b968f6b03940c8879e8aeb0a6c6b0829d001215d23cfc04b09a633c408ec34f02391e7628c8c668f0713445d2834d0ba623e422c81a301d209442c5476185362f72169c54d12ee14ec52482f505a51a862268758839b073444c469d91ba224a0b8ca5f0d3a05c4350863f04391a86018849d0d42357c6f3850d076e1edc3ac87490cb6216c611838a8d4300c42608a468c5b10dc3ab41718062130424e81711116226c46683b70cb621520b8c69d0062130424e8d5f0d42120431f8617144a163452382dd021605c431687b511322274426875b0a9a087c0ff87030e1a2b34272852302f207c400b4171876e05c2393c4370bf905c6085862d0eb619dc0ff8853043e05c2350cde71abe0edc01884c1093a1a8432d86b79726216a350c8d9118a2174131859903fe2a64303469d806213044228835093a20cc1db882d0cb707fc555405580aa33ea124c7db04561f3a02acdef00aa297a0acc58f0b0501566f3890d161e357c0ac83b702160154523824914fa0f065a2879280ab2c3c0188d5f02b20f040858a5d02e2196c02a851b0a321dc4043879c80ab01546a1465b948e19061948d9c87830edc24e884514a62aa46474159806212740ac863b078220d44268689043a227444c85b90b1e160c40d43c18c8220e4428868903fe0f02320cad30d120874676879f0fb21eac42b8853102615342c785b908060edc51389cd05ea1c8439387030cee1bec2cb8523040e2f4c5d94631923224020acc031093a056211cc40308de0edc4aa874d0ea21b4c36e86770df6255c62089c300461db4103820517a613b4324813b0cfa02120acc99902b22b6c11c88971b5a21cc60589f513b908e61db823903fe2144473823f109108e63378a4b0e8e0bc461b41599bc2379c4868631168a29742a685991a3a098c5fd874d0ea21d4c11c801905a21bec33081588c63100c31887f712aa04ec5944631876e07fc4d8866f10061d1c3e445cd864630b22c1c54d1b8a29c22a8c93b02dd13e627c8bf085530aa4411453d846a1f3a27fc80f139e21721ecc00500120f62253c5b90fe911c6114881688db001400480070e51111e2fe8a4508790f66003873c878716e4446436196a20f0a12fc40304bd0ca62c78aa0863b155c6c243178a3218c2179c3b9088d0bbe6a984fe8573160c020426181ce2e3212fc3b715c109262058988847f10545b842398a9a36320e5c54d0395005e00b8af2841b002467e41ed968a34520f2c03f198505ce2a8817283ab00fc11f41a587b229320c1c45d191105be202816e82ef14e41944147877233fa08ac40b19a1042e12085cc820b12f410640b3890e0f6a050c357151d025e15c8bbc80a7193c33288eb00a61922038c36105a901b62558059826e13b2029c5c502ee14f2021c5c311d500c6036811500e2014c0188b230d1214344f28d3b080210b425d845b0c2a243402188610ff2217c02c8866808704543c1807100da014c591850d00621a244f28d3b0976240c30a890d08b6025c21684010b9a028425d845b1a7610b4200804310f622f44038059859e0eac09d80588087170450a875b0ebe1c3437d8043122a2012021c5c1142a1d7c37d875d143e1d6c38686bb0e06069421f854d12de1f4c3a1802500ae0b3c1d5893313ba0bbc18e85eb095e060c02140a19116221c3fe83d30b8204ec27889631429025e08a8071164601b402980310a1a279469d842d0802146c3c188931176231444082cf0756203c09d8097182e1144229872d00ee13a204bc68908b6185402cca090cb5014e31f8481028e26fc30b8a690b52041408585f908aa141c21b834d012d00c603881d503da2b6c286805310d2222c459889b1b8e34d443d88bd01420eac1db8d5b0abe0b3c3ad80310ebd014e08a80710f0607540f6850d164602cc2e0820915b628543ad86bb0e1a014c2aa81e500b2297416789df062d014e42488790452153402940a180e21e0c0ea850d014102ce430886510c6217c059886683db01b435080710a1a07543c18d25014221a443288631a921fe442385c109522a0c65240a19a4a173402a8d5b1116226c69a88550eb60edc36e8db880ab34942e68a5919ca170450a87610cc21d7c37d875b0eba251c0d886dd076e008c38685c109522c6c5ea847100aa0fac4c782f705ea24fc09d822b18360284429854d0cee08143f2865103da072c33481b3055907563c180711146224c46687990f96) (ReplayFast.packedGroup 6 0x5c32d40e98a3603a20c9c7250b9a2222074ca5d0e860bac1fd8519179901865a28a47028a0184063c5730389018600f8031093a0a4c3ad8a7d0eba287c38687d7006e01840a2842d0542133c59185fd0c8617fc0c985110a1a0c842ed82dd1af20eac2f385eb0b1a079c30e87df04fa09ec1bb8141034203246d480c6818322c443b864b116900861118832803f0514074801f0c860304200842d0852363c01081970a22014411a849d122e1d6c3ae875f0e1a287c37d87d71af2363c3eb8d9308f21f0c2f9813b111622341e986d48faf0a14411856710f517ce6c9846f0be508d60a28cc50975065e2fd854b05ba2b0442082350fad063645c88b5033620e20c5cb7b02fb116464684528183007c61d402185b635c4195817d05ba062a00fc0e9028a00844ea801f080210b4214819705ba06341fa8d5f0f7624344d082290182129c40b40c190fa20244128ae5059e03045cd47c5916a35ec57284ee8f5322c445f880510f204ec1d586d4832f065c4494789851e05621fac3f510950aee19882bb18ad1a7611d88248c23268445888bf10f220844e387551735056661289bc803f03a401081450f761234308801f119a217441588d302ee056200fc70504ea1e24108869d003e112c0e08c348e0b0b7438287ba8e8b208c2c78a708c230fdc17f87c50f121d14308478984ea016a3a2c2dd0e0b132c37ec2231915184642288cd1056234c0bb8d02899720b442b8d03102512362b985fe87eb215c429885510a2129c4244197919a231445d8881094e234a010c6110a22143c0cb80e9028a100421684290dfa0fd4245848d1206008466e8951163a304c2fb81b50a6d0fd6073890f1812132c1fa835300f200f404e46fd8e561cc439686e90092011c02286fd0e52101c09d83ab093a1b56277896314fd18460a287930a1e14443e280af0762344a2f9c9dd1bd221ea2eec8570c22204a15ec3f707f20af418fcb7b08b103a60a2831f0a36143428c82b915662d54073860d12a6133c0028b990332304c1398271069203a42c5431f9abe14340a2831f0c0623fc23785190a362acc56a85dd146a2a9448745dd81ce254c24e84cf07ae001412e8199182512261fb8bc708a10f5e4fc8916863f05144cc833f07ae039c18f895304b22cd451a43d78a3614646c4433f964a15aa18fc61519ba0d24604430b96c6020211bc2db11fe100c45e88cb1bc616644e1896d185505ae48289c2828b05146f340a1867e028449c414582d612242f9805516460c7c0d68d67028a222c444888d103216e42c1884a828b12240b585f300aa2c8c18f81ad1ace0edc11b814506161e243de87e9116622f446388551046232c6f1840307ae33042b082c9190e1d3c3a88203143e1bec32889cd00da16fc5dc430b9ace0c2c4738d6706161774201862f076e1b5412e82110426055c03d8bbb0e0a0f2a36ac30b0c5e153436a860f00f61d3410a8703183118be468874510b5177623787a910b50c2e45888531042230c45f831d08de37b2173c8bd1042230c45f85570bb908de1db848902d617cc02a8b23063e06b46b3877100f61b5412e821102ae111c577801f0d3a094c01f81a301ca026414d82370aea002418581f50c5e006c173843b06591b5635e86d50fb2239e3cb88510b06207a3ecc3b7080624fc3d483cb0d9e1b4c49b874d0c1e234418e88288f5332dc23787458b72160c41446d5922a22ca35ec8b10e8a230a317cadb042601ec35e83cb0d9e1b5436989370cba1d343178a0d1776231a35ecda70d7a15344a4479f84061942195c8bd1162230c43c8c07117d06b613a863b0c3606b4108431f891205ac49988e702d612242f98055164609d43dd832b186a0c7c2c688cd10ba20ac0bb858286571ea4481431f82d6239c59185f300aa09d448684890f76003c61a858d0422055c0b2814f16ba0c7c5f6837306de0a246aa82a50f3e013c3ad830b0e061f64291854b065610ec5f348e7891205ac47389339ace23fc16d899908de18143a38941126614ce29988cc926712a448b48e7891205ac2f98055164609d41088aef003e2fb40e08289186a116c48488e7121a1dc403d89c30d9e250449b879f119a234c42e831d10551e7e254879e92132224449888d06522062473c4031a5622c445a8329103d1f664cd85228f7722f446288210aae13223cfc2dd0c551a760918259007e2bbc54f460d81ce28d414b84588b4f0edc484448982d617cc02a8b2309121f242d387830c1a1e7c219c7db000a10ca306c7c9000e35843da45a78c761a22244c16b0be6015459185190a360ae447f864315660b6c073840319da2664223846f076e085454f807b0692270c22c86cf093a250436c891709fd111e577801f037e304a15cc275057225ec6758047008a0a9215cc903186a169c15c42db8d3a222a14bc34904e503a62da80e9123d05ae2f980551646065c286844705b615bc56d829700a2144410a821100f6021c12e82710c1a05ac24e8d6b1846239c1db846f13861b3c36a86d9143e2e843e144478be60154591850d032e111c445888d10961f6440c85b909110b6e2f980551646065c02885110a1e17cc02a821504222a7c2ff808704e210f40b582db0f7614dc1b78be6888f14442f980551646111c286819700a2251c48640518a22143c5ed872b0e66014449986e8928f))))) (q (q (q (ReplayFast.packedGroup 6 0x5444064029802e02dc0d0828901f600a40ac81bb0a6605143dd82dd04f21d746b48a1f02361d120acc63f090209d430d40fb802e0734286819702b203ec2da41978a1a146c28c8ab301ce183425f84c3041a2e640ee81970291068605b80170052068412e827504e605144cc81591aea1d1c4a081210a65056623f834918120562124c557139906ee46588d91052216c468812113b20c720c5c8d9118620a419488d0816f005c05b8289005206ec124818b15a9092631f84810c36185c66e824d123d06ee00b80b7005207340a28ac115aa0a2412481bb04462c82124c599128500a600b862d0051062e6b382dd031606ee31287590eba1d2450f860704d60eba0c5c8cb1186210c1ae8828823b07e455440b7823a02dc0c582db028a2b54147816d076e0a5c24e824903750a5e0a28999051e250c2cc811b02e209ac41e424988921e720c5c0b7002e18fc19f870515a9047605b801703160b6c0a28ad5051e05b41db811d0377359c16e82790eb61d7433b8a1f03f20eba08ec11d041a12fc22481598a3605620c5c027097e130c2b840b7802e00a421b856f031606ec63e8601016e013c286833509f613dc4878050816f06ec00b818b0052143405b8249097e0a5a143c50f0a22012205bc18b0ade10dc26180e5089202dc09885f909fa28ca08ec4c3023906ee00b818b00520a84027850d00a200340738149036e096c143803d081a0d4c0dd42a185422c220c5c48103150a8631f82a10ae212fc224850d00a10a86261811d052d02fe4cd80bf10f106ee1278456819f226443c88bd10a6033c41041a1820e094a05fc0bf117905c631389910c0d041e577821081f7070454f407d9142224446588c30a9e21fa02ec47f020e1032014c0170052016e58781708053005c02d84c3097e1274271843f0052116c225848100fa083416d80fb05420f5c12e81488053016c24e807d057a00a41748d6700ba05b45ad81bb0eb61d6436e81a10fae2a043dd42e980b6127415e802900fa005c31f861b04ea1c12173c4390ae617e215ec05b093a01f400b81cd087e138c16d80fb054205b41db8145122e1d6c36e8ba102a210e424642a1919a228c58a8d23110223144d58bf712f1073631f833e83432234463816f10f900a646688810aaa00a203ec05b093a0684286807d039a0b745ad875b0dba1c343eb851d08120edc6da85f1142237a20e6cb150ab106ee5ad875b0eb21c343a481ba8343005c02d84c3087200dc27c85fc831718fc1da861a82db073444d4151900e046c402405d9142232c46c887f11a2017442d405b802e009c02d82db028a05446b3816d051e09e43ad8a7d0fae1eec16788d682a3051421f84e305b603ec28d8159121e116c51a860d02a1056628c8ab280b7005c0d0847f0a1a016c0c582a5009e282c14485110a1e056213cc2dd0c49062e00b850d004e1124288818a84c3088c41f41bb91e635320acc72b0e521ba4008872d05e215540ac41a18a1a1444487818b8a1e1cac39486e900221cb439a805d85e215543c4405b802e009c07284e3087e016c16d814501f601743c5816d0316181422d845283171d1c4a0812082db2334256854d1189048616e8994813b0394519405d80b601340258017004e0174090816d08fe120c206851b032a2acc609826104e602720b6c0e508a5048600b8027023a017421f84e300b60b6c07d8145009a012c21c812108b6103428d81951566304c130808702a309740a84121824201346aa8b530a0503ee46588c30a9a03ea0a8c6090e9a1c0c11181ba828b217435b885481f703ec465405b80b61e4a08ec05d01ca11240c8804480bb012c026811c80b7005c21c850d006e34dc00b8297004f18fc24089bf0ad609e466e836f123a141c2808dbf0872017200bc145002e133401880270852342c1fc82eb06020bfc62a863b05d22dd414d87c914f211242db802b0a2232bc6b3825d00b6054441188cb118e29c4226871e82a331a438587490c5e183c2268cb680b7359c1734027828a005c266803102da0a84174818b0f062754013805b038a02d40d0869b09d200ac1cd845902a229e41268099042d016e0a28017099a00c4150818b02da1e0c1fa831f0579009e0b68145002e133401882a103161e0c15e83f513aa0ba41908d0b004e0c7c5e3830500b611641268ddc864310b42fb80b518520e6c34d431f80420c7c111883c863f0c7c1118840863f22e443f84a711a1062e0a28017099a00c415082e90976101c14d8a7903be2f2424d8367182a062a174c04d09ae0a743da85de857b0cac44442a1899a18ec521833f0c6e237462d82e9072e062a0b6c5110a1a051400b84cd006211ec25d81a30542067c028816d154a304a013c4cd1a16009c1fc830517990a8623d84cd05361f2414bc44900a109f641e88451086046c41d427b8b96222a11ac78d0f821fac333402b805e00ac1ff4149829209620f3c3f9015e017a0d0c2c1057e062a0b6c5110a1e051411a802f02d9065e14b858a8317361c22c40e987ee0fe415e830103150186030887108321fea030c415083a1ff2013c3f707f22f1c18f401f86660cc41b581f4802f1e4c5238145085a007c018849d00c22c8c2ff854b04120a4c3ac87150eb61c343818def0b82297c0c9828d14ba1d0c616802701d2317c2c78927065217742918c310312) (q (ReplayFast.packedGroup 6 0xd7c1ad84ea808f145428b8046866b2d342294137826e2cf2199c91910b1070e0e18dae86631454022c51700890cae6b387490e2a0cac6ba8a61124a325a195c8d117d6230a190c58f16ae17d218fc48707c1049665a835302fa00f4092430d8bce27345a1430783e626e451b4305997e08a468342e989a2134c00442e78fae28fc41142bb8e120922106c703177507d600280090035077e21a85fe83b715845fd41cd8a9a2fea0e1c79303462c8a0d6c08907bd068e21a866d0126194c21a88e5002617fa0d0c5b91bdd06362ea8432830b2d3c297858a82cb1c245cd41018d2202ca02ec487177e186c3488bd107c1016e31f85f8805b16ec44e8b1710f900ae31f81c2804f005c01a802709a60a742e8851701ca0a7415e4027806a005c013802b099a134401685690ada2b6c28b805b001a039c002844702920a6c3e48ce304ba25d431d818500ba085403d808714b2359c0b28d450202374a02dc0350056005c016856d0ad2152c268802700b606820a8c2271ba629646b381a31ade054432e874f198206320d1ca950e9a1c0c63581518c96054440b816110610686004808307b216542368afd0756144c39581418b1e192c084c313147d00b601a802b09a2133424e8027002e145c016800d01ce00140a485d905361f24671825d12ea18ec0c281db0a92142c1758307166629646b380e71a4a02e403c807b02ca04240808d448213227465b85a6820326cc3a6874f0da61c642c083371812116c4e18ce4805b005c2858027006a00ac01684d1002e016c04183d915fe165423685b70fea2de2016c03500561344266849d004e005c02d8009005e006c15d802d087606b429e871a80b71454023402d99ee00243ed808307b231642018911005e006c3e7843b057500ae013801700b600b428b802a80a304240a0402b802e15b42b4802700b600d402885150a862de4015873d00921a8c3948a4300222b6c1678c59076e2e8c51c40cf8fea1caa02dc017006a014400580e7121e001422c85d7069a0d0c52180ce80a30a6c63b402d8346009c00b85150a26142c5bc8731005e00b400d873d008e01242ca85490b6e1fd4394805b061a0cbc1b681f4804f00d400b85130c7a13045c3863312ce009c14d85b71ac21d8462c8009000a1cac2c880510ad215b457e857508da29c4189864a80a30dfc01ac017006a145c289805101ca04bc15e405d81d22a943224051802e06842b6850b039a014407385130a2e00d40ef84dd0292097400b856d0a1601442a28513006a1274106827519ba09dc1738c09123a17dc1fd80af15ee017417484cb1ba6088c080405d80ba374a174c1e30c210b9e4818aa4839b00d425f8017034215b42a5849d039a039c0028149006a005c2858513093a0974173820d9ace0832173c63f0902337415fc91d1811073628585170a2a2de465f872d0bc61a8a0d0c035039a06841cc84e107e617fa0d0c0170a26145c28a80350342013c02480e703bf0a9414341cd802e144c28b8515006a12f425f81cd060e06860ef8961034215220efc1df15fe152402381db12e9077e47d81df12ea011a15ec04b050d0a9e4fc862285432bbc12c4297918a157c440420d83160834303428791f2096a106c74d0e8e1c0c4a083f11126234c07dc8c50c96220201ac0170a26142c01a80271ace145c28a820d01f62de402380450e661cb435185e1074e2bfc226854b0e3e273457e420d806a009c00b85170a2a01340278049054a11220a8cc1102a1062e46c818b10b5079e2dd887c83c72c2c462418b851e062a0e6c4370bfd068e28b801681f7039c0e6890e81d300f455140cf8346126c0cf8113182500d607d8c9b002e03a42898035019e039c0e6ccef141506860f185e0832f15f44da862482cb1af444c4035802e145428b850b0069056645a889d11a232dc15340cf802e142c067402b8a2a145c01540fb802e03ec28a85170092039c224890f036e240a0a8cb0d10f9040641c883310622c7c3fa40fb8062005c07484490a2a145c01ac05118ca0e3401a40e98062005c28a85170a26033c245880b03ea282c0288035805e00d2067c0170a26145c28a890f08a2365c028802f06c600d205fc5bb111901f658c88ba80bb16ec57b405b921e11446cb802f00360d8c19740518a2e14545bc872d0e621cf435185770e5100c6285801680532b2c00bc029002e18f4393801700521304018802700a218f431985b7170e0a7408282e700b601742e983970722359c080807d08b611fc54f8157017e03a4381870d0a46033a074c7210e9a2734506882480bb0a7414d846d0ec216546248c5919ee16642a7405b898218cc14e805b0ba60e5c1c88d670202116c1c9878118a501460288029002e13040188b87053a0a6c31e8633126210cc1cb839100ba0402028c01700521304028803080b70a7414d83ba80a313045c3863d0c6601441cb845901ce0a1a028c29d053615c2014c017005212f4018842707f20724013805b057e03a41808051028a266407d85330f760b7409086a11ad103ee28d860d156501462868a2d00a103a600b84bd006207242138489178e11fc206845904e6039c1088165005d016e00b8029097a00c4013805b00bf09f4111814480b712f4213805b03ce1434074405b897a072421383f9178e1164073805e8053005c014805a816f) (ReplayFast.packedGroup 6 0x9c260802b0c7a18cc2db854b0ad2359c22c8453066e116c1958dd90e3e1d3c2f487191b562fac48d8824805f36bc0e180170a1636bc0e18017004e0014260863d0c6616dc430851310d6164403888670bf210dc017885f0e02157c38f81d880e3152c2b4856d03b20c4c0174055800a36bc260863d0386005c01386330b6e144c01581050a16359c4618c830e3a2482022c11701da04f2011c5910b2e0154290401b8b3e2e42004c5d90c6500160e18daf002e144c6d781c3002e142c6d7801b0386001402680170a2a05f40718044800f16144484005800a36bc0e1802700e20a7a002cdaf0386009c00b8071003618e42db85d707660024002800703ea15b40118c7e828305944ef413781ca05f2092cb5113260d82067c1f10b2617a2053c02f10d5028e09d87fa801300140044083910e23bc458400987b2020c004800708da033c2ca4071838636bc00b85131b5e006c05181c3002e23c402585d9004e31dc28a8a430512013c092817d0d360fe40658d5305d610b428585170ee2089c1fe874d0e8e1aec331807112fe31d2051c1c31b5e005c289804f038636bc00b85d9003631dc0f0804b004e14542858a431ace0a24092817d0196354c051856d0a92145c17580a7166635141328b650ee220b2053c8611a92218c4368847014e0ff43a68b330dba26b43fc40a38096354c2ec850b1486145c4d0803705de1dc40a8407190c221944338c7110bd00be42f864b10cd00a62558b8a80470d8c684401b8386127426684d109a6008c1ec82e919ee0014041800700360edc017840300e2005c289872b0a1616540148c591746283458b8a390ea211b416186fb0ada028a014c0710c76008c17484d309a2001400381c3002e144c395802707b2020c3ed829f045618d43e785b7160e11b401487f50b29028e574832e80e3008c52784d309a208b2011c0231b5e070c289801680ab0b242b08bb31821008e01181c3002e01c402a89a116661e3c2b08a5680ab008c02a8071838600c202acc5f0046070c00b84cd004e015403880a196661e4a038c0a10146225c44c887300e2206a084c3131371028e52e858f0146212442888130c960eac08440a383fe028c23840a18142217a053c8650806218a051c3b70b1e1412050c86510ce2054038c3ab028101560e18d5e80a72ccc52c4023814e008c464836f014e13340e1802300aa0a6c4f784d300a608c46664053893a23240e184cd11b6227c44788cf00aa0ccc3a48701116e23042c78cc10a4606bc46a4023899a029c0e180231106225c44e8d6d113623dc39f870f0aa61472011c0a70046154c2b28822804727bc029851f099a029c10481c311b6071c24e8023111a0e243e087eb116a231c1db87370e821b6437d83ed167232ac5e982f705ea215c66787410df61cdc36c89cf015602a4475867f0d5602144cb833f05a9008e26680a7071a0edc0e188db093a333c39b86d907da1d0437d841716721ce44a289570e7e1c3c50f80530a3e27bc10481c701420c3c09b885110aa2f4c011884705360b4a011c2f50b720edc66787370db2008c39c894512ae1cfc50f86e5040e081432487e50cfa1aa4051808500e2265a169c4d317b608c6073897512b60d3209bcccf0e6e1b6459c83b707da1ce44a289570e7e1c3c09b830f199e1d0437d873f143e08244598bd304620e8c2de8629104508c61db8ccf0e6e1b641f680a90156273c0118b3911d619d433f86b3010a0bec3b689968143236c1db802316720fb40b784110156028409bc93d1a722402050cbd310f60e9417681370b262bb2029c4cd014e070c46d849d11be17d439c873f0e821c0450f870f0df6105c029889b0efe220c44b889d1ada226469084a717a627cc1908a490b1e0b241d185e905f207c468040538386127405388df099a236c2fa87410df6105c39b86d90e7e1c3c39c894513de08240e38231076e255c59c8b6b0046028445a88c7117e2f4c49e8a7310ae0bd405580a900a61f942ce815b138106be0ab85468143029c46f81c3099a236c2fa87370db212744f7820904622dac59c8739128a255c1db87410df6105c39f870f014222f449e82f506be2402050c0a711be070c26688db0bea1cdc36c849d13de08241188b6b0e7225144ab83b70e821bec20b873f0e1e1c0421f85970b1e30bc4d78157059206bc011871505a61b9410381ff040a000c42a86c701421eca169c86905a6211a0d7c0a711be13344f781c311b610fc14d81af0a8e232c42d82d3927a18c2118c5f50e7e1c3c50f87390e02221c446888b1112163c61789af0b72240416989cd0bd230c435781f10d25029e67d80a70aca15742858820814f08c42668cd713de0ddc1c681c3099a236c2fa849d0e821bec20b850b014d04de1d582ed137204dc27740a78bea1cdc36c8b6b076e008c39c894512ae1d0437d873f143e1c041c88bd3014e33cc2fa87390e0230bc4d785970dca0b2410381ff1766204a053c1c710ce35dc2c789af0b2e0b2440a8bb3147e057c053896a872321943ba86e4871b070c6be43778bb20a6c31a864712b6039c023436f8aae209a199c5b9076e289c17a82f70fda1e4436d870b16060ccc480435f9232214a0b7c8b3110e21dc0b7889681830304443435d910e270c44b435b8b3220a21a9c53b11950d3632388e88687177c0938638867f))) (q (ReplayFast.packedGroup 6 0x1c8c1f7440786f61b3209ec61b027a18621afc35f0f6d0ffe31d8b08847f127c11f401f803e0fda1fec567035d0fe64ee8a7c87eb128c4b243f38c7e17ea1f7c56717350f6621c8c38835f06bc5cd43cd96ce18121ddc54d0b861f8c2f3439d906e21144168835106612c42328696823b10a41fc4115823a262a062c37107bd01be21a80930189015e56e8114804b0b2416880190e1a0ee449185c10e8619dc0128623029a1d643ae86e30e2a287c5b6844300ae01bc1c186510d321b0c1a0858f09ca249c4d2818e873708ac3fd438f87722294456887517ca229a174c6f70dea1b4c3a482e918862e7a1c6c87b076a22f21b9c25904a6049c15240d78b822f0a036c06d09d6035c1bd86c485f70a7414d843285ef21c444288871106045c56d8b85140a26aa15cc3ab073505be0468d88821b1b74369811715b605bc0868db28543328c4b68b9c84eb11845b38a8683f7025424883dc83af203c2dd88088373213c22e885081b7036c22b414f800a2252088c8c30ac220a2083cce910c502465d5893b1759022e31181d70c4d01ce1d584611975018e21785fc809f214c2a688548093352c31a839d0c6d00be13a802f1462013c0fd8289029e012429c8221005e18ec31f809104ea0e3403d809900e6052403182a5009a2a7468683f90852305203bc2cf0ff5018e29c81110571013e110802f0016053c31f82a100c61434027406384ea041c017404f84ea0964091803b00ed0126110814f0c7618fc0488275009e0a84285850d100e233444588b311520b7409d841908ba128c27686f50de61b8c4a08b6d0c56032c024404f80c600bc110800b029e18ec31f809104ea013c1c6807b0132022c12c8077024616a42898c35100e233444588b31152116c09d84190772128c5ac4077807e06e424b8c34809f07ec0178221029e18ec31f827513e2108c1518aef054a0964027807709bd018e110802f029e18ec31f809104ea018c0fd828914620ae64518895112e268c692888308ba0a7c6c586f2854300bc13a8a3080c7053c31f863b0442268c017809104ea07ec1448063117622bc40783bf081e28c4449845d140e2172110c02f001a002c0a7863b006a07944878c0914ce0ae457d41fb805e09d44ad810780ea084a031c9a300c6090451881171a4a041c452880310a22a0c5d54107822e041c19541f7901222ac42b816b881e0efc503410797561d6c3ac875f0dba1b8c37d83eb07da041c0fd884a820f2f4c22e818300da1114221837d01ae0ad434386b3170a0bea017c09104ea00bc08382110426026415041119a66268c08b8d25121a044442e8893115e0bdc40741118222221442581fb0b820e22088c111109e11740b58baa822308ac4028801185a2fcc2e082210711041e13a8213022230d42d685a504ea00bc048809914c6048a017c111186a09d408385ab005d041e0fb8275020d07de0a78111186a18ec31f827517da09640938213005e2f5c1b4837308a22f8426e82a4836b201c459897d10f504460a7863b012209d40f28bb7022207dc5354111822230720a7c2750c3606d40a7800503cb121c01a41b584ea186430d8375001604444e980410cae01d40f2414f84ea186430d8375176e06e40888040812309d447682110426009c0488087071e06d4020814f0c320dd430d414f84ea084c043821111da009c048838f029e36240da863b0776012c28c819e877703ac0a482a504a90e3e13a838e876b0ed44ee438f99c22fb200fc38f003d0ed636889ca8767215c3258852874f27ac44d43a58b322a1a1cdc13b083a13c21cbc8790b1e21f21c9ca8b111109262dc8248872316a430e438d84ea084a1c4cbad09622b5a1c2c3bf096228421bfc1f91b450dde1dc89d7184d0c4e45c81d906250dbe1ef837114a107be2c981ee86c7128c4ee42f3859e158c20c83ab12be192a058c4230192024c05840018002019c1798b6d070a0d021b0c4a9093e2174002884e86bf1b9c3af434d90aa21742e084a30c450cc601d849883c30784402404985120952023c5150a2e0cc4023804915fd0cce44b88a108c22252008c89708b622842308895089e243c008432f95d628ac228432b909e0c8611588008627203442d889111b222b409d84190946283c61342f9838a1e4a17bc45d140d0bbe254896912762ce2176cb15000a045a169cbef10b5045e16981171105042e55d810b1b410ba65ce83cd10fe0b3c46142e388ca1eb2170c28f109d0b4e08b8a76853f1ffc4f0889684cb06dc630825484632144251884e816b0fec1fb812d016907c60f88cb0845b28546d08624844f116c5f041f588462dcc49641f1809a04b417082cc816b32c405a83dd001a124c17141e1814a103c5d441ad886a06b20ecca93115a22e422e8890838f018443b841b1005070e47680930c2a1ad416c83e2835f1d5450a417d91261c94484416d83c60fba0b2c12d027d05463ad8626827f136c00284e0827b0dd424b410d822e04341e5411787720edc44a410d95261174456410582da228a076c0370193025421a810d019101561dc88ae805f084c54f809503820102015c893027e2312004c58f12e6271a002c009000a0dfc6d74009838600146d78017004e130431e8b87001224d402a802b005d038e1c5891b0e9a2094410881700e31c0c325402b838600146d780170a26) (q (ReplayFast.packedGroup 6 0xb84194851311550d1e2cc86050e9a1c0c1a388490a260eca1a3c6050e8e25041478b950a2635a21a1c1c5084e17f431f8a5f0a960d1c429884910b6212c19b859906850d1e1148821102e20a440c835b12550d0e16789288087171402143378b320e2a19ac74907150cbe2328954863f0c7440b4107820e2e24426430588c20efc64242278e021d2429086050586089a181c37117f106f600981bc85e7223465188aa80b710e402d42ef8a36023a16fc567147d0afe2028384847f117411f42bd83ea0f7a031c63f00c5035e251845d0772153406b875b0da600941e44297885231f455c89e70ada0c0c00f84f7039104d62578134852b151460a427f8c7618d212bc005089d05863018160831f0f940c7424388060bba110c40f092d08662aa88fc825304a41a1420f81c20af2075c4031521023e0478d8881bb03746c440e181c23622044c0891b11021e0438d8881cf039c6c4407580ea3622006c00d01d5002e00580ea800f222c43083c3000d082e40e84651031016622e805883d722b445c849f1141079624f83ab170a13bc23081a4838f15bc41e8ae30e9616c4173406180c2071c44341bf9136155c40d41b590262b2442441af83e606b62d889b8834b22e409d880c833f21dc43a87fb10921184207840c831f17c46da83ed135602943fd417d92621e4a0bdc4b119b105b668b888a82c30e2c6e4411f852a07ac54440bb896215445d5406f812600dc064806f01621de416f88ed0f9a0852058c0b113d501be037843513f6047c0d684250175040630d849513a503ee0fc8161162502be21580af19e902c6216866d016213f44fd40df88ba0b3c2b189a681671aa435786950ce2192401c818f094a0f1406840a781262dda046cb270a5101c642883611099011e4398899112e15dc44e40098f26002401ac63f125d00263c98009002e01c401a8569038900d60028009006a1e4c0598c5f1342029c0468393008e2182053c9a102161bfc38089410e3e05b42c78b95012b22ec4158ac91101023608580a701f603044d0808d0b76192c04a409b91a621bc176885d03fe0a5c06f4071800a1e4c0598009002e00d4080850b021601c4435886706522052038c9a100e222c40f1809510f101c60be810b01360234320875b00e22092080c0050f2602cc004803511a621bc41582ed10ba22042b381ff0062037e462802b1a3102ce0048b33002d026e5ca88e0812b06bc410408d90f221f4194881680bb224c46988bb101e220446282f31055011e44983d3109602fc4ff4009800a0f1c243800908e618fc02e80b317c20c7c20084350bee10c46cc8337013618742c680df12a216b404a808d0a62127426e88fb008e040446988bb133e22043e988cc82030b745ad87590ebe1c5437d857d0f89037e243800900ba0c7c6cc809b0c3a0da4059843502f62cc408080de82f7017400484870136187418f8d9906d2090c2d9409b80ba02cc21a8431090e002418f8d9908e617dc5f0863f000a184c04d853702f6299c3ef83471b12145c523820b1a6505ee2438d991662037c53481019426335204dc10f037e083c13f405d801211cc31f8487000a0694688868d14a2032c21a843100ba0b7c28581010d6a026a080c005090e344428580cb034a187429a8219013735445238be305ba05ea02ec487001206943468431169e114424e8435058614bc5fc861d14d208540ab8dd3000a350c1f88a570eb61c0c2c78526801308840048c6c803b1bcc4a0809a8013017431f8221090e00141978423086a002418f83351662137450984e11942040400e8bd101be00ec12b8511033d0406243800b0201037e00e8bd10695002602e832f086210d420081e50c7e121c1618d1101be039c15f8b4f08a212741828b5b0eb61d7c38186fb036a1ea42c78009147a2672197c0050442079424383db1a22037c15f832f088e16ec24d8d030f75126e110848707b634440f280df057e2c04223c5bb088d0cbe24383db1a22017431f80e7000a145c28a832e888f2044223883a83cb017431f8221090e001442288bb03ca0f6c68880df01ce0afc462882b0212340c440817705ae233428b8d8883cb001402e863f1176121c1e38401084610d4218899f101e220409d849b119a145c0f2449b800a017431f88bb0756088424387d316fe16342c787110c3a231437d8cdd04ee13bc16f849d0a610afe16f89511a3d079608085151b11040600280e7121e284c26e84e119420a1a02ec00503ca009c080861b086a337415f805c892f13bc50289ce889f207431d844f103a00bc41b8b0710ea042456588a68213159c0f9858f021219e2248ccdb14d616b45ef408180c202041e48077100902de05b880e891b16841368b82891727d45cf4489901a22e415c887e8903120445a43e990a2207c1f488b4831b174c0c64417882e20ea240c4811119120e4048db7100d120640488ab028e20fa17ec5670eb21ae41d5897105f911fe45483b9111511ee43a83b910e10fde45383b9111102d61fb83fb016a04b465883de88e321341df884e88db228c1df88ae86ef11741bb444f900208bc427407980f23622226c635025e18ca02ac0551125112e42b88b5184e22aa224cb6f114d111e6818329051e20b220bc8310c9620ca0a6c6e5029a14fa03bc0770ff9104632f82b8881b127c5034409970a) (ReplayFast.packedGroup 6 0x7402d807d00522274201845d09460ee43f587c10896215c39d875b0eb21d7c1bb80910dba1b8c37d833f0eda02ac4d48442805302fc00480330c3e004c16e801d00b601f422e84a30b7602bc22589e903cd00760048033017e16ec30f81d7005218fc03e8d7b0946117420c801d09d900a62fd8013805216ec0168013008e018c45a404780520b74016856d006e138c6e980a718d900ce2dd88aa805b00a405f861f00662c7c0238825005a3742023c5bb005100b6009802f14be00a416e856d0c3e00242dd88ab10fa00b431f807d09462b9422e841506bd00b601482dd0ada16ec43e8013001222ac30f856903c624bc4f5807d005a011a019c0290b762b7a016cae504bd00a600980090b6e00b40be863b148609fc2268029012a04fc05488c71152226c42a83bf1a9600bc5e781f90066020c1548054806700bc5e788c709220aa401940a9805a05f42db80130c7611345218095027e00a413f8d4b005e2f3c2dc8ade812b09240148013005a18ec41189eb1a6100a6009802d005218ec024c9eb0f2500a62b68569002616dc016863b089a290c0be80090a9604fc05a802910ea205c43c8873072e212441883bf01f500a6016817d0b6e004c31d844d148604fc058854b002600b42db863b089a290c2b4856d02fa04fc04a800901da00a44558257009100a62a58013001200b40be85690ada0254076802910ae204c4298109105900a62b489430a96004c01685b70c76113452185690ada05f409f8379012a002407680c704c20efc20585b7148612742df858f01be1dac3e887a3102207e433d866f03a61a2c37f82c700520fb429186750152057206fc58f077e18ec06f80fb157a20ca076c8a5103e22d4458885110720efc2c780fa818f004c01685b70c761134521817d027e360405ac63b016300bc0244095806e05f40048873113a206c44a8899112e21342c780df1106025404dc22f0ffd02560be88971132206c3bc81091069020e00985b7148612740be800904161e5c1d58083118e22a444d888b0306117437a86f90dc6287c221857b05cd020e2dc83c3115608fc44e40558ada15bc019c8bd0b7222fa016c1770ad2078c2b6882b0026152c016803300aa00ac6a040558012015442e88d30b1e026c01780c68067018c009402d90ba234c0bb856903c6163c2b68881105616fc2de8013001222bc3f887990f96152c03e83ab01be224c01689a3114611b420580fb163e01bc40784ff0dbe1b7450f86f703de03ca016c8810b1e20ac0168109108900b62118881075620ac01b80b1101e02d4019841d05d60c6c35d87210129004e04181ed0b7603b42b48083000a078c6b385af0342152c468887d104a234c2e485c7002622d40de80bf004e0b3c52f80f7101200ac44e802d08ea11dc5308c93011a12e40af823481ef009c52f887d059e001446988250fd61e343e08033083603dc44e84bd03920bac18c83350d7103de1678b1708ea11dc494812516a219c43758ac509720542009c083000a03b42b481e311a2068443e85af0026359c29c84e315ca03dc22d872f07b610d46e940f7800a234c2e488250fd61f0430287510e921bec07b81d7083a2bc409a8bb50c420bf207bcbe5111a068c63640f3883a127c07b845e818f03ec422408381da15a4041817d0a96068406385bb148d031e0be81e31ace234441288ab046620fc063860705e60974476823b03ad031e3a6874f0e061b7450f8a3f0a4205f4469887d059e0c54188888d152e031c44e408381da15a46b381a10a96020c46888bf10fa209445588b5035e0e92041c0ed0ad2359c0d0854b0106241c0798829103a2044543874f143e088c0da40f381e606b43588461114e042441b40f383e603cc0d6c8c310fe042442140f38d6203260d68a0c810703b42b481a1006e152c06488b9103e22c43f08803014e076404181da819300dc0648829103a205c410846117ca0e9440c8751014e1bec15c87f28193359c01b80c9115a230c43f80df1122029c6a240c9819208ec40288010ff60e941d585b105bd032601b80a7189e1d3c50f8306814f10d406480a681db06842a582dd03f6082c110803702ee00140be8797075609244638823115216442de85bf08c207cc20881c701e603b440342498b72317a076c43501da029a0bbc177119903ce45484610b2211fc4458c4f082a1d343a7875114721b4c50f86fb05962e740f789dd09e212940798aec844306842b9420b90f616e443e41a198be15b40d041fb919616e446841ed800a291a0ddc4851195062e0c5814908a6115c1ca8432831703944894169842a05a44ac821282db0eac11040c79646109c2fe84270056031c0e483fb098e13cc658841e818f109c06385fe824304841138758818f109c01580c709ea0f7c2138cb3009a0a52063c02b16be123c1b580c7098a0a52063c42703f624b43ea8b808057109c59185fd038a00ac3368425012613f4279848f03da2d7c166402b838a152c21385fd0c7e05f401583d9002e14340dd853305ba031c105816d03e6062c232884b064622341478a230b2211040cb418b909e22ac6e7870915cd031e063881310aa215c6118c050491031e14782dd0a5616446b4402b838a152c21385fd0c7e05f41a18027018e144c0c58347112600ac17188ae868f031c1a18a5d1abe009c1a3820b08ca)))) (q (q (ReplayFast.packedGroup 6 0x1c466f8223131a20e2050c137025e04b419280a108c504de072804d026e04bc12d8155041d02860728255036e0d240c880a1008105ae07384568267027c0998c46819b1b8c3a481d9141a18143048445088616842cf80f1056a0e0c01c80cc81371f5c2e0809a82d304d408041618222040205dc5a3051e0a64114881d102e02ec40c40f380de1e4a076c82302362082052c87b113622a440380a508260e2204dc1750c461d6c386854101360bc411787fa819703cc076404381e6032c02140b381e6032c059404581e6032c022415d81e62ad20acc0f301962cf207fc0cb01e603fa0a9c0f301962ab20a8c0f312d5000e0798002828f03cc326413f819603cc34f413b81e6194209ac0f30c91049607980cb11d5046607980cb0ce9044606580f30ce1043e06586548073032c01c4109819619a2080c0cb0cc9035e20180d681f72c3c40840f782c21812061c087179a030a079c7a304521eaa076c2010f3d016e02d883881bf220c22e889681b7012c1b940cd8d8e0d02065cb410fa1032601b80a6818f0ee417440c185ae0f6a05fc599111102de1d184a109d5020e2108425168e0f7c3c38c7d011e010417f8082816b0acc16a4059894a0162058c2050cdd02ae0558b7d020102ae58886168143044c08780db069e01e204ec47d0139025604483de8117039c22b894f0315012604586430092028404589a303b20f0452380950ada26640558c4307ad0256050808b134607641e08a4701620b6c47f8105122e0514115875b0ebe02dc36986dd0df610ec04a40b18142022c4d181d90782291c59983130a2600746b38a8d03520562057cd1d13221e92050c0a1002d022e050808a8153188c05486248117138c1e0830f148e005c16d80b10116188c3ad87590eba1c343a486e3143e02bc3ca87c70fde20a446188ad119604441a981f3139a02d42f5859b0b3a0df41d686c90d9619c43278467019a2db2057c26f003602bc3f388a7117a20843c28dab07ee11942ab848d0bd6101c221408b85b616ec0dd85c108fe345c41188a90fd21ef445e8599015e0f343a386a70116111205ac1730b9e0a445ff40b187820b6c523801709c60c3c4cc80b11a2e208c45487e90f7a22f42b084b509661664057874f143e273451f85c90ce21b241d682d103b502c61e08a47023620841148144815f046c2cc8d170c09022e2cc86050e8e250431186270116171c08c88eb0d82076c1ab82c9068102ae16d810511fe100c4d182371406076408b87590e921d6c36983cb06ba224444283a5111102a60bd82e0812b299420182c309d620bc59c408181020e92041c36d06590206106874c80fb024c0b4406181120f7202dc3e9116500ce0df851c805b2ccc0374023804605f402d4013804605f400e88d900260fca011c79300662ccc009803300aa016c61f800500fa00b444e8873112e228419985910756008c3ff82b900c21be2011c023112d00b603e80130066015402d8c3f000a020c01688b90047077c011402d921a020c03e803300aa016c0028539005a21f43bb884910ea1644182808103f22b6c03788308103127c543830504ea1d3410182010dba2a9c1f5402d8b6e00cc02d80050026015461f807d010600b40408022805b102c002849f08c22e1437b86f50dba1d2437183ed07d600b41d28445013e0bac06585490a1614540a9883b010e01e2041c07d00b6001402a8013187e020c45c887f10b607ac40681a502d9020e02d80050656004c02d8c3f00fa00140cf80830362127c2308a0d03ed020e00287510df60cac0d8840b03c901f6009805500b630fc002801d05da11c403e83bf115a0c84040c8ab0b22229443a83ab00de207441b82df0b6200b203ec89d10e6225c450833307561644506874f00c3287c16f881a8047076456d802300c222344688a3b0a1622fa030c1d900c2206440d881d105230344fa8b8480c30eac0f9856700c2228445681eb170a1bd437c86e3143e110c2bd82de80c31644064402390fa1ebc3ee887110e6205c43a887f0b7e16f451c849f0b2230341e6874d0e8e1d4419e83390e061b4c35386fb138611140c18bd300b2019c2f2867100462f2a02ec591150d016e00e8a4680ab00cc2858013129a07142fd85ff084e10a402e80050c7607646b380550e0e197437d874f00c101560098033129a07142fd85ff084e10a402e80050c76359c0ec807d00b6015420080c10102223445f887d17ca2342040c1d9010222443fe888910e2157c54086f50571020603e8517071e0f2c03d877080ab359c02a84170901016e6b381d900fa082402a805a80bb004c2ff8429085a109c009894d003a017202dc0c100b60e3c040407d928a1b4c37a874d00c31814244405b80c222443fe83d302761fda02ac1d90e0e197436b874f0c0a22b445c8843101a051c44840478846294418183de806700740098177006630fc0fd40338492231c02388c70b2200740bb8005115205f40198797002607140ef85ff1136313c21d849f0ea2257410540478b7234ca019c7970f7211842dc88a8805b28840cd87b88053127c0b5401d802600a400e81df017d007600e80130bfd007601485bb003a234416e861f087610e40f3807d17ca142c58540298c3e075c2dd869c803b16ec30f801d0d3a075a00ec01303be002401985c70b9216ec30f8013017e) (q (ReplayFast.packedGroup 6 0x7142a5804300ca019c01c805902b217b2033c46f00ca0d5c1d483cf197617b404281cf0d020462032c37b070e32ea021c9830eed00e65918001038a152c03f8005156e24341e38c4f0e9e1c643a686d30412047c1dc846f00720f3c042867d0d0619fc088810f03d2099c53a8065008621ea02cc04b121a01fc0028ab7077209d41bd83a914be11bc1e38c4f0e8e1a9c22280d301aa03443a6870308322f6402c810102a21afc5fd82b3068216fc0a9405980fe001455b890d078e313c3a6870317b21b4c0008b2304120ee4237826700b219f404283cf0566148c0d5815b14ea04ec02a86c30af20d0202ccbd917f6148c159815b0269012e52f890d00022c8c104807f000a2adc1dc846f078e1e4c05e81c500b2152c4ee84eb016e0ea40258c4f04ea1d343a787470e061b4c38c86a70de20f2c1e4844501a20acc06a80d3010a00e433e8683026a043c0ad85228097243423784eb07522774591807f0412001455b85990b4201943bb832f00ce2f4c0254065968a297201cc2b305aa1aa435786bf022200e41a085bf030e16842bf40598dea1d240774001921a2c8c081800114be082411c8de68037212443d8817050221f2000c01b0c062c8c03f8103023e001455b890d08de0f1c000889b10f6276c06c86f704ba084c03d810c8003006c08f87d7078e2b6c301807f0206001455b83b9121a11bc02c80d913ba08fc13686f70dea1dfc386810d019a0534000405994fa006e03f8103023e001455b83b9121a11bc1e3801b004601645a2856f1a4a033c37883c9058631f403286db0dba1d2437b8605053e16440fb4065878e34941dc846f0c06049437b86f50e1a03345d8803280b3008c08f810300fe001455b83b9121a11bc050874d0ea21b4c36e870d0df6016421d803308062ea41e5813309d9016623780a10ea21bec3a686dd0da60ee41e38d250be205fc14f86f100b2153407f81f680372c8c03f8103000a2adc1dc890d08de0f1c2bc850d0036349403286a500fe001455b890d0d9e1b4c36c874d074a05fa032c3c71a4a09041dc846f04ba09cc30483550e9a1d1c3a886d30dba1a9c37d83cb0792110c222829f16920194159806c803701fc0028b230a3615e408f8ab7121a1dc403d8087055e006c201884d11361dfc00188988037180c03f8241023e040c0028ab70772243423783cb0d9e251436986d90d4e1bd43a680f50886111406d801b00d601b2092c3c71a4a13ac14f83a1138a2ce2067c3c71a4a040c486846f128a1b4c37a874d09da30346bd4003877211bc1d28be50b321534040874d0e9e1d246428bfb02961c3450f81cb04060b241688003028e0eec06786c7024a16e4252834104e905fe0978898823f1e4c599890d08de144c011850b134202842d8830d0b3221e41f7882081e31e2c18640ef9bb2143468e40d988de122c4ee406787721d343a387510da61a9c37d83cb088a278c5e98067010901fe1e380d900fe00c455b407f81b2142c486846f148e03bc3ac87490c0a128c1dc86e308860d6430481b3088a03c43af86fb01b2147c03f8019056600e435789dd05a901fe077875b0e1a1b4c3ac890d148e128c1dc843f00fe180c1e3846f07920f3c20a8015109221ec40b87d70b82033459740ef921a291c25180ef122e291a077c50b01b103ae42489cb10a5036603f8a7d14ba24342378a4700fe05fc55b811f0ea21bec3a386630e9a1b4c1e380270216297c0758415059e0e0411686ef07920f442f783bd04c6091c12280ef03a20364342812482ff03ac523846f09460adc0bf84151396251436986f50e9a13b430482ab0c4d05fe613884881d711bc3ac8749023e03ac55b411f878e009c68e40eb88de291c3af86fb0946047c64880eb14bd047e4ee887881d70f1c23787590e9210fc304825d0eb61b4c4e5826b001620c203fc07f148e0f1c30183c10092051413e822501d901fe1e0856d13ca14e4187890d148e180c1e3846f020602bc0248027155e2b1c55b811708060e942cc874d04ea0e7407582a102fe005403f8aa681f322cc40f8557116a008c08f4001877225143a486e318420f243048a0d058a03e4084810102761afc0004035933200d43c941898e2619bc2be857f040a0cf419c818902d106862898012833f0d442c540cf8a9a1c2c38f853b02f20eec0a38b3681871534372866b18c619ec0e9870b0e3e1c640e582b10dc205e41dd80cf0165014626b80510a361464061419b8b221c5c3a687b3088218120a7c81f103604f6254849f148e001455b4103827a291c08184a91bcd04f60818005156e127c6f3411f8b220416459881f057635e2081c90b00e1036e4508899020a0e940a740b38b721ecc2bf8a490bd202cc0fe40998c3229bc09e400d8b92047a005c21304222bbc12c80db0132040c005800d010d062e5f0818b14a1064624e84551345062e0f881f48307008c0a0407d886a01f20bdc1530e3905de21881c319d905d626a8c9c807f00fc198408f811e0f720b9c58f1ba504de3ff897d10e504be45381e110a503962b0877c813b152c2ff404b8d020422007c04b01ca02740078137050e04bc160845882db25041f841378a320272050c78b0c0902766d780e50142114c24387b1000a06dc09b819501b609c412e809d02560a2422d8a470546146c03c80891a8a18243a389410c4e) (ReplayFast.packedGroup 6 0x10042178431020601a65578ad3077e0dfc0c7400f833206540078b2b19a610cc1ca851902d5011e01c851b008e1464073825a808f00e428d80470a3201d412d404780d2011c1ba83670b15011e01c80691792011a034c3dd07c210c42868184808f00e402081d50a2614346758069093205f402f40398072094409385190a36039c03a80dd0a1a01bc034804700f616a42498c9b033d011e01c82510a36146403a850d024e01bc03480dd01ce011c64d817d09320d14665858a80d30f741f084310309011e01c82510a32146c073807501ba049c03785130a1a093417d80470b16332c02081c1042e017a023c351012e0d9c1f040398a3614640368039156e143428980690b120964040899900fe03a40be829d008e0d42040c0ab0c2a0202034c5130a1a01b401c8ab700d205f414e829b086601ec4cc8047808e116c23080610edd011e02380890f25011e4cc8079008e02e421a809505862c3c41e81cd1075011e0ba8046810301846c0407b8c7602aa034c07b193601fc0348a6b010210cc095831702de16a41c8824b0b1502060ee81490ce6162a03fc5130a1a01b402f407b8a2601bc14e83d480e701c405c8435018a0182038c42306dd01b628c851b05de01e4095806d00de01c4125821280e309642c58ccb04e501be0c68b9880db162412c827306ce0d941f04039800a003c152803903ba09641398349194d00e628d8039000a1434289805e80c310d4030406b8e922a1a033c75b0ebe1b7437d8ba9053d01963a687510dba1bec5d6829e8097012c22e829e80b3180c37989410342188a02ac8971132220c06f83b510e5014622e89650b820e24439404f85ea0572025c45d078e34945e1875b0ebe1b4c36e86fb13920b0c0924049867a0ce40b4404588422cfa01ec0c10079010e4668005115100f61ed83dd05b205bc0204039890e146404540258dca081c0c4401f8f26311400f8093034601f44278853005a01bc42a8177042a216c0a2815702fa0204428401f803e214c01285fd087610b4424884b0002216c01a88510756213412f8ab700122c3c344882c804b007c429884b0002216c01a88510c76217401c8855002e013c42781b904620d343ad88130e061c3401285250302248a01cc84b0002216c31d885d003e00d44288b3310920eac20a8039109e06e411884eb0da203aa01cc84b0002216c015c5130011007e425800110b62d14424801f0c76142c42e884b000200d44288855002e06e41188964803f2d14424884b000200d42fe85fb15961434216854b10aa008c03887a11099006640e8005105500564598b4500fa005c43d888b11521054000845d0946232c017886907560d7a009c283116600544458013115211742518cbd11922d1450b887a8027005400b8012802b01f4009c823047a2322006c00b11160004465863b19d9002e0be88b3000a22a4005888b00021174465863b0a1a004c376880707fe208c43d8409074d002e699807d1899000e387870d0eba066c5ad400180060f1c000817d148e00640058ab7002e009c52f8513003a1e2c4d080e28017000c000800b0056006452b80031a5a0b3c232855f17f5002e00c80030c060f1c000817d148e1e4c05e84390bfe152c005802714be042c6f383b7002a214c3b9884905a6204c2cc82cf080a2c5c4c3800d08ee11d400f4015878e00040be802714be042c6f38b230412000c52384e3002a296a00fc171011a12e40af8160802b16640ff83b704c60cdc649826916ca1d343a38753096e12e42e480450e06198c05886610222091411482ad14fa1a3c0d381631619002e6f38ab708ca0004591817d0006291c25880af00161d6400a8bab162e0a3c424400b878e1d245cf825d0015006600c800107b21e4a00cc003078e00040be8a47002e2adc3c9802b0176212442a82bf1099005622482b68007000421b87570c060f1c000817d086e0124587876504f9000600080150006047c286857305f1005662f80230006243408f807f000a2adc2c88c0d0e9e287c23c801510f61f5c0394015921a30343a6870d0006301c18f400387822434237807f000a2adc1dc801f0c121d3436980151646000401c83e5023e000c1e5807b14ba11bc304874d0e0616640728c190429005600c8015079d000e23786090e9e287c2738a5d0b32039451f8002803f2c8c01c8001121a01fc0028ab7023e0ee412e826314be007c1d2859901ca1d343a786d3143e00f420c84e716d201443df403d88de1a9200fc07f000200e424e826314be09746578a5d08522d14287856f18fa007c18084330a22326408e40398f262c8c01c890d00020f9408f807f000a2adc0e2803d00b2012c1d285990e9a1d3c3818a1f0086014453880039026000c4114051885a16dc028805480b311bc301830f082a031c4ee404b94ba00f65918001038a152c216803900fe24340028ab708de2d1410e850f006e00f45bb808702ce084412e80d90c122b3c424874d0e1a146c6f44039921a0004591820900fe001455b846f14be012c20a8419007216642d0859f1b7a071419783b90e9a1d1c38186d30d4e010c221844501a2035408781090d061ab404280b5079d00e6025890d083236f403f8005156e297c1dc890d08de0f1c62787470d4e111406980d501a21d3c50f874d0da61c0c13a804b083210540008b230412))) (q (ReplayFast.packedGroup 6 0x4f40018a5f0046009c3bd881910e222341c983ef0e3e009438e402788ba009c1cb887d102e1ddc0bd89cc804f11741d5840904be2082010c06307ca001431d8a470006045c52f800f027a007632d801e803313bc276845d07a500160318005148e000c52f800b001e04f43db87590e9200ac4cc8643000203dc56580be8023032403e8b3302ed003e486800b8072002c02f80f301f5002e01a817d148e1d8c3b4805f01d9000e026800f00460044032800b0a3e000c00f80e5003a00646b38009005e2adc305852d077e07e432c8066803b05f457a80348033019400580e5001e008c0828011078e003c0058003003e160c0a7881b104a1dac10c801d1332046c00c83bf074a01ac13a846101861d3c3a3871f06760cf45fd82010e32072c3538c1f01650076007800b0022000c00f8583103608643b58825078e00240178ab710220efc0fc80c28023002c032800f118e008c2c7801d1166004402188230e8a340c38f883d00d600ea008c0650016003c4638011003d0076005800f00ca231c00f817d148e004614783291045002e032801d148e002c008801d148e05f40028ab700060194007802300422664013889d112e1644035870b0065009e00e8a47000a2adc0be801100422664013800302060194007801f01f21184014805700be205c5a287f2804f003c00f88bf0f1622c4035870b063a2082010c01f005e18ec24889428023008400080108043019400e8a470016007c010800502fa221c007888d156e007c4cc805d1031002e00588bc803b004401e801d004e003c3c5807d0f25009e007800114f5007600f828f00821d643a4875b0e1a00040328003001e00fc00e805b004e22143bd888d1116220c302860717e605e40cb846b04da080c024405b801e007c1478041007e0194264801f051e01043ac874911e6007401f875b0e1a016c645801e80b70194001801f00fa1d8c28e822b073625dc403401d801e0072020c065001e09e201fc7590e92000400f828f0c3e0194001800f0c0a181c07e826d007e009c13d88850ef62234441819708d20cf45f980cb021100fe2a586030c3e0274217850880070044036800f0006019400f8069000a2adc020803f117e208402e88bc8083019400780f8807f003c032800300b603943c582270e3e01a40028ab70c0601b42118023150e1d34381852105862f841ef803f161e01bc0ba82fb075e00140418155008101be07280f080d3003c001878b00b6019400f8a4700d21eea036c05b00ca003c001801f02fa00d452387bb0f1601a6072812080b7016c01cc0390069016e0138ab700ca003c00f805b13320004446888b10320174443405b801e008c001802f0f360194007802f004e2adc1dc805b00d227440138ab7077200bc00f8a4715a6128c08a4069884e10a421680688083096c0948bd6807700bc4cc40038076009c55b8065001e007c1d8804102fa00d45238001111a222c40c827b0fae000c4ef404187620102034c027156e0194007801f004601b40178ad303f21f5c03483b900b6120c22e830a80db26640008a5880bb0174500831c808301040084069910e01164458819028221c2020c0010076206443880650002222c2ad8887001e060c00f403b8a1e14440228423001e01a46d483dd008200ec0898122808301a46d480710082067459140698846019449683fb07321d8c17240458846019428880751b9a011415e4065803e019437e40678b1e2092032c04d00c700b43c9406189d613b41d580a2802300444cc4021805e008202fc229003d003e007804d8022011e4cc80398002357400f4011805e2c8a007c011001e16dc01c851b008e146428680dd00ea039c07085130b0e0634129804d00c2018c65681d500bd018622d825d148e268c0308493054e2662030ccdd0931013628d851900c2011c03a83dd08620044073800f01c2063421789a307c20b0c52385130b6e007c05480a50eb6026c14286bb103e206c50e8816808f00e44f6800e807b1bf400f4011801e00e428d80110a3203744f640118a36003c01c8011008201c44f6851900e9004601c81b700722a6c13b82710a36003c28c850d0a2603840c6805e801f00e428d8047032a1464286806904aa0134008808f07b600f45fc80e90072146c289804d0a3201840238195002200f40c5830907ba36a40b7850d07b62fe41b580690b12003c0cc806304fe13640a1839f026210ca008c0390a361464026806100d2011c2898589001e2adc00f8401084610bc2188011005e09fc5238191122e2b4c3ad875f03f219dc37d8907077e04da008c0390a361464034801100de01e2008c42f0846040c01c851b008e003c55b84010a3201340308195013e02e40968639148e007c008807304360242008c011112e019c4c5404d807201a412a825d0a361464023800f156e06640ca845b022629ac656804113320dc4026843300da01e403883df013e02b40b28103080218e452380650c1101ce1df8da307d901b60238039032a29ac034851900dd013601c851b008e0654535806904aa044c0208519009a01b4037c2ef04c901b6039807880d3011c28d85130a32003c55b8195003e037403a824f0082084c038806d195a0dc408183df080210c421a806880db146c289851900ea011c0ca80dd008201c41278213001e2adc00f806107ba) (q (ReplayFast.packedGroup 5 0x2d14676800f0006297c00b8ab7000e00041dc89990c76291c251801c800f001400b8ab70f26002c21d85ff0a962d1467680090046003c0018a5f000e22241c988190c76291c251821e801700240118793000a003c005800314be03cc00b8ab7001a11740ec888b10e2155400889eb0c76009c523401190e22b6c08b888314522b42006c00501e6005c55b800900461e4c007800b0006297c00681c50bf6006456d81170002266431d8a470022268c3118013051a0d7c028851f12ca1d6c3ac83a9131e21cc36986e504860f9c1028207009d00360798009000a000c2a5800d13320004003400d800a03cc00b80090006297c006847b0035003600285730a9603cc00b8ab70012008c3c9800f001a00844f5863b003e291c1fa8044801b1e4c002800b001a0054523402181e6001400b8117001600640078ab70012000c11f881b020e2272004c7930016002401080a7157a18ec01b8025812610d40ef800b014e000c19388ed042a33241f140218012011c31d850d000a33b200cc88b14520bda004c009000a291c03e8b45001e000c52f80191116170401340198006003c0028a4700122d1403e8031156e128c149875f0df611741fc4011956e045c0058adb001e291c2518003052601543ad86dd1b66327c22e80d70719002600480050016190c67640098006007c002800914be291c0058011002e045c4d1865a8013000c52f8a470016001400789eb0c86007c0088017156e128c01281931115001600285130045001628580050032003c0018a5f00421e4c0e289eb1666152c31d801f148e23d43ae875f143e1bec18685130011009e43883fd103100961dc865a801300241c98397156e11741b140218a260064010863b148e00140168297001e002455b84a3004a05b438e402593420c341cb83ab0bd605cc6d5402192960016002805f1035006600c8037133200040058793014e357a00cc56d13ca266400080050ed2220a002c00f0016000c52f8063000a2adc00c899903b200044aa87510df62e14029887080330f94031800b003200842b485ff078210f2010c063003200843fe822b003d0086010801918fa001455b800f08ba0f94031800b003234940018a5f022e04f40128a470c76144c04c801f04ba07fc11586770ece2024145813e804b003c2b68603027a0f9400580590342012a010c3e500c6002c00c8d25000a2adc007813d14b2117403086f70da61b74687802100ee0b3c3d34021825e003a00cc3e500422b2c031800b16662b6c0028117156e003c09e800314be009c00c86f50dc60344012402787ca00845658b3300c6001408b8ab7001e04e4012c5131342) (ReplayFast.packedGroup 1 0x238c00182290002209a001c85900032c8c3c9800500162d140008177004900063c980050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1876667 : (runProg 6 (evenMask 217) (s1876667,get4 s1876667 0) p1876667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h28 h32 h56 h58 h59 h61 h64 h84 h91 h96 h105 h113 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u49 := (R u113 Z2488 113)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1876667 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4023,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1231 57),Z2223,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z437,Z4112,Z437,Z437⟩,(R Z1529 u96 96),Z2358,Z3415⟩,⟨(R u70 Z661 70),Z1777,Z2482,Z3776⟩,⟨(R u28 Z953 28),(R u7 Z1968 7),(R (R Z2725 u49 49) u61 61),Z3920⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4041 u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1336,Z2251,Z3231⟩,⟨⟨Z478,Z4130,Z478,Z478⟩,(R (R Z1582 u91 91) u96 96),Z2384,Z3596⟩,⟨(R u71 Z720 71),Z1833,(R (R Z2562 u49 49) u58 58),Z3828⟩,⟨(R Z1055 u69 69),Z2011,(R u56 Z2768 56),Z3944⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4060,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1428,Z2278,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z575,Z4150,Z575,Z575⟩,(R u113 (R u65 Z1685 65) 113),Z2411,Z3663⟩,⟨(R Z789 u96 96),(R Z1875 u5 5),(R Z2619 u59 59),Z3863⟩,⟨(R u70 Z1102 70),(R u57 Z2078 57),(R u56 Z2811 56),Z3969⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4079,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1483 32),Z2332,Z3339⟩,⟨Z618,Z1741,Z2433,Z3722⟩,⟨Z860,(R u6 Z1924 6),(R u56 Z2660 56),Z3886⟩,⟨(R u71 Z1153 71),(R (R Z2168 u105 105) u122 122),(R Z2856 u120 120),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1269,Z2227,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z451,Z4116,Z451,Z451⟩,Z1534,Z2362,Z3446⟩,⟨(R u70 Z670 70),Z1795,Z2486,Z3784⟩,⟨Z1013,(R u7 Z1976 7),(R u113 Z2745 113),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 (R u28 Z1380 28) 32),Z2257,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z490,Z4134,Z490,Z490⟩,(R u32 Z1589 32),Z2388,Z3632⟩,⟨(R u71 Z727 71),Z1842,(R Z2567 u58 58),Z3833⟩,⟨(R u6 Z1063 6),(R u56 Z2025 56),Z2788,Z3948⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4065 u91 91),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1454 u61 61),Z2304,Z3317⟩,⟨⟨(R Z579 u92 92),Z4155,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1701,Z2416,Z3689⟩,⟨(R u1 Z798 1),Z1886,(R Z2645 u123 123),Z3874⟩,⟨(R u7 Z1113 7),(R Z2138 u58 58),(R u56 Z2815 56),Z3976⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4084,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1491,Z2337,Z3375⟩,⟨(R Z627 u69 69),Z1745,Z2444,Z3739⟩,⟨Z889,(R u70 Z1941 70),Z2675,Z3904⟩,⟨(R u56 Z1167 56),Z2181,(R (R u56 Z2881 56) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4032 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2231,Z3198⟩,⟨⟨Z459,Z4121,Z459,Z459⟩,(R u32 Z1543 32),Z2368,Z3495⟩,⟨(R u70 Z677 70),Z1800,(R u121 (R u113 Z2523 113) 121),Z3791⟩,⟨Z1034,(R u71 Z1994 71),(R u56 Z2755 56),Z3933⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R u28 Z1384 28),Z2263,Z3257⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,(R u1 Z1644 1),Z2394,Z3644⟩,⟨Z735,Z1849,Z2579,Z3840⟩,⟨(R u6 Z1076 6),(R Z2060 u120 120),(R Z2801 u120 120),Z3956⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4069 u91 91),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1468,(R (R Z2323 u105 105) u125 125),Z3321⟩,⟨⟨Z590,Z4160,Z590,Z590⟩,Z1710,Z2422,Z3708⟩,⟨(R u113 (R u65 Z828 65) 113),(R Z1900 u69 69),Z2651,Z3878⟩,⟨(R u7 Z1126 7),(R Z2143 u58 58),Z2843,(R Z3981 u84 84)⟩⟩,⟨⟨⟨Z391,Z4102,Z391,Z391⟩,Z1512,Z2342,Z3382⟩,⟨(R u6 Z641 6),Z1754,(R Z2461 u64 64),Z3757⟩,⟨Z902,(R u70 Z1949 70),(R (R Z2695 u84 84) u120 120),Z3908⟩,⟨(R u56 (R u32 Z1178 32) 56),(R Z2195 u59 59),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4037 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1321 u92 92) u122 122),Z2236,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z469,Z4125,Z469,Z469⟩,Z1553,Z2379,Z3521⟩,⟨(R u7 Z700 7),Z1823,(R u121 (R u113 Z2531 113) 121),Z3806⟩,⟨Z1045,(R u71 Z2002 71),(R u56 Z2764 56),Z3937⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4055,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u28 Z1389 28),Z2268,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z525 u91 91),Z4145,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u65 Z1673 65),Z2401,Z3653⟩,⟨(R u32 Z755 32),Z1860,Z2594,Z3859⟩,⟨(R u70 Z1093 70),(R u57 Z2070 57),(R u56 Z2807 56),Z3964⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4074 u91 91),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3331⟩,⟨⟨(R Z602 u5 5),Z4167,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1730,Z2429,Z3716⟩,⟨Z849,(R u6 Z1915 6),Z2655,Z3882⟩,⟨(R u71 Z1144 71),Z2161,Z2850,(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4106,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1517,Z2351,Z3390⟩,⟨(R u6 Z650 6),Z1768,Z2471,Z3761⟩,⟨Z913,Z1958,Z2700,Z3916⟩,⟨(R u57 Z1220 57),(R (R Z2219 u105 105) u123 123),(R (R Z3099 u122 122) u123 123),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1232 57),Z2224,Z3158⟩,⟨⟨Z440,Z4113,Z440,Z440⟩,(R Z1530 u96 96),Z2359,Z3417⟩,⟨(R u70 Z664 70),Z1780,Z2483,Z3778⟩,⟨Z963,(R u7 Z1971 7),Z2736,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4042 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 (R u28 Z1376 28) 32),Z2252,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z481,Z4131,Z481,Z481⟩,(R (R Z1583 u91 91) u96 96),Z2385,Z3613⟩,⟨(R u71 Z721 71),Z1837,(R (R Z2563 u49 49) u58 58),Z3829⟩,⟨(R Z1056 u69 69),(R u56 Z2019 56),Z2770,(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4061,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1430,(R Z2297 u61 61),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R Z576 u92 92),Z4151,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1693,Z2412,Z3665⟩,⟨(R Z791 u96 96),Z1880,(R u113 Z2621 113),Z3866⟩,⟨(R u70 Z1103 70),(R u57 Z2080 57),(R u56 Z2812 56),Z3970⟩⟩,⟨⟨⟨Z368,Z4080,Z368,Z368⟩,(R u32 Z1485 32),Z2333,Z3341⟩,⟨Z619,Z1742,Z2435,Z3733⟩,⟨Z866,(R u70 Z1935 70),Z2663,Z3896⟩,⟨(R u71 Z1156 71),(R Z2169 u122 122),(R Z2857 u120 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1277,Z2228,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z453,Z4117,Z453,Z453⟩,(R u32 Z1535 32),Z2363,Z3456⟩,⟨(R u70 Z673 70),Z1796,(R u121 (R u113 Z2516 113) 121),Z3786⟩,⟨Z1019,(R u7 Z1978 7),(R Z2750 u125 125),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4047 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 (R u28 Z1381 28) 32),Z2258,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z493,Z4135,Z493,Z493⟩,(R u32 Z1590 32),Z2389,Z3633⟩,⟨(R u71 Z729 71),Z1846,(R u113 Z2570 113),Z3835⟩,⟨(R u6 Z1069 6),(R u56 Z2028 56),Z2796,(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4066 u91 91),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1456,Z2306,Z3318⟩,⟨⟨Z580,Z4156,Z580,Z580⟩,Z1704,Z2419,Z3690⟩,⟨(R u1 Z800 1),Z1889,Z2647,Z3875⟩,⟨(R u7 Z1116 7),(R Z2140 u58 58),Z2817,Z3977⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4085,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1494 32),Z2339,Z3376⟩,⟨(R Z628 u69 69),Z1746,(R Z2456 u64 64),Z3746⟩,⟨(R Z894 u84 84),(R u70 Z1944 70),Z2676,(R Z3905 u84 84)⟩,⟨(R u56 Z1170 56),(R Z2191 u59 59),(R (R u56 Z2884 56) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4033 u84 84) u91 91),Z35,Z35⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2232,Z3199⟩,⟨⟨Z463,Z4122,Z463,Z463⟩,Z1547,Z2372,Z3496⟩,⟨(R u70 Z679 70),Z1801,(R u121 (R u113 Z2525 113) 121),Z3801⟩,⟨Z1035,(R u71 Z1997 71),(R u56 Z2757 56),Z3934⟩⟩,⟨⟨⟨Z161,Z4052,Z161,Z161⟩,(R u32 (R u28 Z1386 28) 32),Z2264,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R u1 Z1647 1),Z2396,Z3645⟩,⟨Z739,Z1850,Z2583,Z3841⟩,⟨(R u6 Z1077 6),(R Z2061 u120 120),(R Z2802 u120 120),Z3958⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4070 u91 91),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3323⟩,⟨⟨Z596,Z4161,Z596,Z596⟩,Z1715,Z2424,Z3710⟩,⟨(R u113 (R u65 Z834 65) 113),(R Z1901 u69 69),(R u56 Z2652 56),Z3879⟩,⟨(R u7 Z1127 7),Z2154,Z2846,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4103,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1513,Z2345,Z3384⟩,⟨(R u6 Z644 6),Z1757,Z2464,Z3758⟩,⟨Z905,(R u70 Z1950 70),(R (R Z2696 u84 84) u120 120),(R Z3909 u91 91)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z2201,Z3052,(R Z4015 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4038 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u28 Z1323 28),Z2238,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z472,Z4126,Z472,Z472⟩,Z1575,Z2381,Z3589⟩,⟨(R u7 Z706 7),Z1824,(R u121 (R u113 Z2532 113) 121),Z3823⟩,⟨Z1048,(R u71 Z2003 71),(R u56 Z2765 56),Z3938⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4056,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 (R u28 Z1392 28) 32),Z2269,Z3291⟩,⟨⟨(R Z526 u91 91),Z4146,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u113 (R u65 Z1676 65) 113),Z2404,Z3654⟩,⟨(R u32 Z758 32),Z1866,(R (R Z2615 u49 49) u59 59),Z3860⟩,⟨(R u70 Z1095 70),(R u57 Z2072 57),(R u56 Z2808 56),Z3966⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4075 u91 91),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1480 u89 89) u125 125),Z2329,Z3333⟩,⟨Z610,Z1731,Z2430,Z3718⟩,⟨Z852,(R u6 Z1918 6),Z2657,Z3883⟩,⟨(R u71 Z1148 71),(R (R Z2164 u105 105) u122 122),(R Z2853 u120 120),(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z421,Z4107,Z421,Z421⟩,Z1525,Z2353,Z3410⟩,⟨(R u6 Z651 6),Z1769,Z2475,Z3762⟩,⟨Z916,(R u7 Z1962 7),Z2703,Z3917⟩,⟨(R u57 Z1223 57),(R (R Z2220 u105 105) u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1234 57),Z2225,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z442,Z4114,Z442,Z442⟩,(R Z1531 u96 96),Z2360,Z3443⟩,⟨(R u70 Z667 70),Z1783,Z2484,Z3780⟩,⟨Z1004,(R u7 Z1973 7),(R u113 Z2738 113),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4043 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 Z1377 28),Z2253,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z484,Z4132,Z484,Z484⟩,(R (R Z1585 u91 91) u96 96),Z2386,Z3619⟩,⟨(R u71 Z723 71),Z1839,(R (R Z2565 u49 49) u58 58),Z3830⟩,⟨Z1057,Z2022,Z2784,(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4062,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1450 u61 61),(R Z2299 u61 61),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R Z577 u92 92),Z4152,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1695,Z2413,Z3666⟩,⟨Z792,Z1881,(R u113 Z2623 113),Z3868⟩,⟨Z1105,(R u57 Z2083 57),(R u56 Z2813 56),Z3974⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4082,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1488,Z2335,Z3372⟩,⟨Z622,Z1743,Z2437,Z3735⟩,⟨Z876,(R u70 Z1938 70),(R u56 Z2665 56),Z3901⟩,⟨Z1158,Z2170,(R u56 Z2865 56),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1286,Z2229,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z454,Z4118,Z454,Z454⟩,(R u32 Z1538 32),Z2365,Z3472⟩,⟨(R u70 Z674 70),Z1798,(R u121 (R u113 Z2519 113) 121),Z3787⟩,⟨Z1022,(R u71 Z1988 71),Z2753,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4048 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 (R u28 Z1382 28) 32),Z2259,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z501,Z4138,Z501,Z501⟩,(R (R u32 Z1611 32) u64 64),Z2390,Z3635⟩,⟨(R u71 Z730 71),Z1847,(R u113 Z2571 113),Z3837⟩,⟨(R u6 Z1071 6),Z2033,Z2797,(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4067 u91 91),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1457,Z2311,Z3319⟩,⟨⟨Z584,Z4157,Z584,Z584⟩,Z1705,Z2420,Z3696⟩,⟨(R u1 Z806 1),Z1892,(R u56 Z2648 56),Z3876⟩,⟨(R u7 Z1118 7),(R Z2141 u58 58),Z2823,Z3978⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4088,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1496 32),Z2340,Z3378⟩,⟨(R u6 Z635 6),Z1751,(R Z2458 u64 64),Z3749⟩,⟨(R Z895 u84 84),(R u70 Z1946 70),Z2681,(R Z3906 u84 84)⟩,⟨(R u56 (R u32 Z1172 32) 56),(R Z2193 u59 59),(R (R u56 Z2885 56) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4034 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2234,Z3200⟩,⟨⟨Z466,Z4123,Z466,Z466⟩,Z1549,Z2374,Z3517⟩,⟨Z686,Z1810,(R u121 (R u113 Z2528 113) 121),Z3803⟩,⟨Z1039,(R u71 Z1999 71),Z2758,Z3935⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4053,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u32 (R u28 Z1387 28) 32),Z2265,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z521 u91 91),Z4142,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u1 Z1653 1),Z2398,Z3651⟩,⟨Z746,Z1851,Z2586,Z3854⟩,⟨(R u70 Z1089 70),(R Z2062 u120 120),(R Z2805 u120 120),Z3959⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4071 u91 91),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),Z3327⟩,⟨⟨Z599,Z4165,Z599,Z599⟩,Z1716,Z2425,Z3712⟩,⟨(R u113 (R u65 Z837 65) 113),Z1905,(R u56 Z2653 56),Z3880⟩,⟨(R u7 Z1129 7),Z2156,Z2847,Z3983⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4104,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1514,Z2346,Z3385⟩,⟨(R u6 Z647 6),Z1760,Z2467,Z3759⟩,⟨Z907,(R u70 Z1951 70),(R Z2697 u84 84),(R Z3910 u91 91)⟩,⟨(R (R (R Z1214 u84 84) u96 96) u120 120),Z2203,(R (R (R Z3073 u58 58) u59 59) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4039 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u28 Z1330 28),Z2241,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z473,Z4127,Z473,Z473⟩,Z1576,Z2382,Z3591⟩,⟨(R u71 Z714 71),Z1825,(R u113 Z2537 113),Z3826⟩,⟨(R Z1051 u69 69),(R u71 Z2004 71),(R u56 Z2766 56),Z3941⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4057,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 (R u28 Z1393 28) 32),Z2271,Z3296⟩,⟨⟨Z527,Z4147,Z527,Z527⟩,(R u65 Z1679 65),Z2409,Z3658⟩,⟨Z761,Z1869,(R (R Z2616 u49 49) u59 59),Z3861⟩,⟨(R u70 Z1097 70),(R u57 Z2074 57),(R u56 Z2809 56),Z3967⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4076 u91 91),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1481,Z2330,Z3335⟩,⟨Z612,Z1733,Z2431,Z3719⟩,⟨Z854,(R u6 Z1920 6),(R u56 Z2658 56),Z3884⟩,⟨(R u71 Z1150 71),(R (R Z2166 u105 105) u122 122),(R Z2854 u120 120),Z3991⟩⟩,⟨⟨⟨Z428,Z4108,Z428,Z428⟩,Z1526,Z2356,Z3412⟩,⟨(R u6 Z653 6),Z1772,Z2477,Z3763⟩,⟨(R (R Z948 u84 84) u91 91),(R u7 Z1965 7),(R (R Z2721 u49 49) u61 61),Z3918⟩,⟨(R u57 Z1225 57),(R Z2221 u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1235 57),Z2226,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z450,Z4115,Z450,Z450⟩,(R Z1533 u96 96),Z2361,Z3445⟩,⟨(R u70 Z668 70),Z1794,Z2485,Z3782⟩,⟨Z1008,(R u7 Z1974 7),(R u113 Z2739 113),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4045 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z1378 28),Z2255,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z487,Z4133,Z487,Z487⟩,(R Z1586 u91 91),Z2387,Z3620⟩,⟨(R u71 Z726 71),Z1841,(R (R Z2566 u49 49) u58 58),Z3831⟩,⟨(R u6 Z1060 6),(R u56 Z2023 56),Z2787,Z3947⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4063 u91 91),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1451 u61 61),(R Z2301 u61 61),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z578 u92 92),Z4153,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1696,Z2415,Z3670⟩,⟨(R u1 Z795 1),Z1883,Z2626,Z3873⟩,⟨Z1110,Z2117,(R u56 Z2814 56),Z3975⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4083,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1490,Z2336,Z3373⟩,⟨Z625,Z1744,Z2440,Z3737⟩,⟨Z880,(R u70 Z1940 70),(R u56 Z2666 56),Z3903⟩,⟨Z1163,Z2179,(R (R u56 Z2880 56) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4031,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1312,Z2230,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z457,Z4120,Z457,Z457⟩,(R u32 Z1541 32),Z2366,Z3488⟩,⟨(R u70 Z676 70),Z1799,(R u121 (R u113 Z2522 113) 121),Z3789⟩,⟨(R Z1025 u5 5),(R u71 Z1993 71),(R u56 Z2754 56),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1383 28),Z2261,Z3247⟩,⟨⟨Z504,Z4139,Z504,Z504⟩,Z1640,Z2392,Z3641⟩,⟨(R u71 Z732 71),Z1848,(R u113 Z2573 113),Z3839⟩,⟨(R u6 Z1074 6),Z2048,(R Z2800 u120 120),Z3955⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4068 u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1462,Z2317,Z3320⟩,⟨⟨Z586,Z4159,Z586,Z586⟩,Z1707,Z2421,Z3707⟩,⟨(R u65 Z824 65),Z1895,Z2650,Z3877⟩,⟨(R u7 Z1120 7),(R Z2142 u58 58),Z2824,Z3980⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4089,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1497 32),Z2341,Z3380⟩,⟨(R u6 Z638 6),Z1752,(R Z2460 u64 64),Z3756⟩,⟨Z898,(R u70 Z1947 70),Z2687,Z3907⟩,⟨(R u56 Z1176 56),(R Z2194 u59 59),(R u57 Z2928 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4036 u84 84),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1320 u89 89) u122 122),Z2235,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z468,Z4124,Z468,Z468⟩,Z1550,Z2377,Z3519⟩,⟨(R u7 Z688 7),Z1820,(R u121 (R u113 Z2529 113) 121),Z3805⟩,⟨Z1041,(R u71 Z2000 71),Z2759,Z3936⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4054,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u32 (R u28 Z1388 28) 32),Z2266,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z524 u91 91),Z4144,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u65 Z1670 65),Z2399,Z3652⟩,⟨(R u32 Z749 32),Z1852,(R Z2593 u122 122),Z3858⟩,⟨(R u70 Z1091 70),(R u57 Z2067 57),Z2806,Z3960⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4072 u91 91),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3328⟩,⟨⟨(R Z601 u5 5),Z4166,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1721,Z2427,Z3713⟩,⟨Z845,(R u6 Z1912 6),(R u56 Z2654 56),Z3881⟩,⟨(R u7 Z1130 7),Z2158,Z2849,Z3984⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4105,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1516,Z2348,Z3386⟩,⟨(R u6 Z648 6),Z1763,Z2469,Z3760⟩,⟨Z911,Z1952,(R (R Z2699 u84 84) u120 120),Z3915⟩,⟨(R (R (R Z1215 u84 84) u96 96) u120 120),(R (R Z2217 u105 105) u123 123),Z3095,(R Z4017 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4040 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1333,Z2250,Z3211⟩,⟨⟨Z474,Z4129,Z474,Z474⟩,(R (R Z1581 u91 91) u96 96),Z2383,Z3593⟩,⟨(R u71 Z717 71),Z1828,Z2541,Z3827⟩,⟨(R Z1053 u69 69),Z2005,(R u56 Z2767 56),Z3943⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4058,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 (R u28 Z1394 28) 32),Z2276,Z3302⟩,⟨⟨(R Z574 u92 92),Z4148,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u113 (R u65 Z1682 65) 113),Z2410,Z3661⟩,⟨(R Z786 u96 96),(R Z1874 u5 5),(R (R Z2618 u49 49) u59 59),Z3862⟩,⟨(R u70 Z1100 70),(R u57 Z2076 57),(R u56 Z2810 56),Z3968⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4078,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1482 32),Z2331,Z3337⟩,⟨Z616,Z1736,Z2432,Z3721⟩,⟨Z858,(R u6 Z1923 6),(R u56 Z2659 56),Z3885⟩,⟨(R u71 Z1152 71),(R (R Z2167 u105 105) u122 122),(R Z2855 u120 120),Z3993⟩⟩,⟨⟨⟨Z431,Z4111,Z431,Z431⟩,(R Z1528 u96 96),Z2357,Z3413⟩,⟨Z656,Z1774,Z2480,Z3775⟩,⟨Z952,(R u7 Z1967 7),(R (R Z2722 u49 49) u61 61),Z3919⟩,⟨(R u57 Z1229 57),(R (R Z2222 u105 105) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1876667 ok1876667)
