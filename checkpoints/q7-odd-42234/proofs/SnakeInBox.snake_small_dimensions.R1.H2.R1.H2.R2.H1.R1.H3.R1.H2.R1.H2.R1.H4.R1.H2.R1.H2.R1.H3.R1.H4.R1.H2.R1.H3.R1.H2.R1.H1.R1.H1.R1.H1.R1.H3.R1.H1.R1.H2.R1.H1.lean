import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2452929 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 11275378728) (lf 1204357) (lf 1204357)) (lf 1499191) (lf 16040730831) (lf 1007699)) (node (node (lf 1220629) (lf 1523736) (lf 1220629) (lf 1220629)) (lf 1126004372998078618) (lf 136354476007636) (lf 1153060608667254972)) (node (node (lf 12684861589) (lf 138551351017536) (lf 12684861589) (lf 12684861589)) (lf 106115691421881) (lf 6510338127) (lf 3277077)) (node (lf 101716168335525) (lf 1646665) (lf 1612349146718330950) (lf 3490133))) (node (node (node (lf 1188989886728896521) (lf 1105944) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 9076626847213796245654) (lf 15101206735) (lf 17114783975)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 139100906021037) (lf 9224371956933029675162) (lf 9445881521099197104318)) (node (node (lf 14966595743) (lf 17047388244) (lf 14966595743) (lf 14966595743)) (lf 9445602264933595545760) (lf 1144036915530023070) (lf 3457321)) (node (lf 15906218149) (lf 972891882211819716) (lf 57731273498697) (lf 3408225))) (node (node (node (lf 253969) (lf 1187864) (lf 253969) (lf 253969)) (lf 66524816023605) (lf 1744981) (lf 1153058410315055288)) (node (node (lf 10330428900450345582600) (lf 126455917625396) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 174826577117214) (lf 68725987057741) (lf 17249050849)) (node (node (lf 106113677910173) (lf 136354877866086) (lf 106113677910173) (lf 106113677910173)) (lf 55530505183301) (lf 123709890961617) (lf 3522871)) (node (lf 106114751766697) (lf 1679437) (lf 15906676941) (lf 3391851))) (node (node (node (lf 401425) (lf 14630920282) (lf 401425) (lf 401425)) (lf 136901614280873) (lf 972894631594852500) (lf 1711436586065690716)) (node (node (lf 2214830107) (lf 13423296584) (lf 2214830107) (lf 2214830107)) (lf 140200551833759) (lf 139103322218709) (lf 3178761)) (node (lf 100617059377319) (lf 8412634141899923931268) (lf 1876069) (lf 3162439)) (node (lf 169328549208084) (lf 15906513101) (lf 1144045712428351662) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 12885991488) (lf 1597587) (lf 1597587)) (lf 1396149973103861782) (lf 14966972615) (lf 2023635)) (node (node (lf 46732801187861) (lf 14630469656) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311901) (lf 104576584825608357357961290) (lf 141304358953151)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 106115691389089) (lf 12913153249393756454942) (lf 3424537)) (node (lf 101716705222821) (lf 12101424440460528091144) (lf 196819964190790) (lf 3424599))) (node (node (node (lf 630801) (lf 1523847) (lf 630801) (lf 630801)) (lf 35737953558581) (lf 15101206729) (lf 2039929)) (node (node (lf 3691241495) (lf 126455112319016) (lf 3691241495) (lf 3691241495)) (lf 139101174472885) (lf 1810525) (lf 17249067261)) (node (node (lf 12819095703) (lf 136354072559706) (lf 12819095703) (lf 12819095703)) (lf 13356277955) (lf 1585320401457348640) (lf 3211569)) (node (lf 16040468655) (lf 972891882211819656) (lf 57731273269289) (lf 3375461))) (node (node (node (lf 1433745) (lf 12080783412) (lf 1433745) (lf 1433745)) (lf 35737953443865) (lf 1531274456545771588) (lf 1024123)) (node (node (lf 102815008792731) (lf 12483739702) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117051) (lf 105180088500219139439820828) (lf 17249018049)) (node (node (lf 864779649745649808) (lf 17047683192) (lf 864779649745649808) (lf 864779649745649808)) (lf 1459221260487196741) (lf 123709890896033) (lf 3162431)) (node (lf 7084346957107568115856) (lf 5436448837) (lf 139104127590605) (lf 3359091))) (node (node (node (lf 1450129) (lf 15302008932) (lf 1450129) (lf 1450129)) (lf 1116994424628740264) (lf 6375923735) (lf 14020088513050138345532)) (node (node (lf 4093911069) (lf 15302344804) (lf 4093911069) (lf 4093911069)) (lf 9371810785588751483038) (lf 139103053717709) (lf 3244301)) (node (lf 819750800968704134) (lf 5302198343) (lf 195720049893444) (lf 3490121)) (node (lf 103915996995749) (lf 8707854109071898132676) (lf 17248936145) (lf 3375485)))) (node (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (lf 105015777091735) (lf 1712209) (lf 2056371)) (node (node (lf 99516339626131) (lf 16643981336) (lf 99516339626131) (lf 99516339626131)) (lf 1423205656064065564) (lf 122610379350227) (lf 140204578824415)) (node (node (lf 6375612447) (lf 138551887888456) (lf 6375612447) (lf 6375612447)) (lf 141300197744801) (lf 140202833862863) (lf 3162395)) (node (lf 792726454291169416) (lf 114912455614661) (lf 135805189808295) (lf 3359067))) (node (node (node (lf 1679505) (lf 14630838362) (lf 1679505) (lf 1679505)) (lf 35737953558569) (lf 6107603027) (lf 206716307046456)) (node (node (lf 100065692762246) (lf 100067638165556) (lf 100065692762246) (lf 100065692762246)) (lf 139100905971869) (lf 53332555816989) (lf 141304358969569)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 13624729795) (lf 123710025212121) (lf 3473717)) (node (lf 1071961176731410598) (lf 6107553867) (lf 66527500509225) (lf 3506533))) (node (node (node (lf 1695879) (lf 1523857) (lf 1695879) (lf 1695879)) (lf 106115288719541) (lf 119311307530389) (lf 16980599003)) (node (node (lf 120409073885339) (lf 119858981978166) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117039) (lf 139103322218715) (lf 3219847)) (node (lf 99517413531813) (lf 117111747289283) (lf 9445746397716005191840) (lf 3375425)) (node (lf 12550856883) (lf 7315497029) (lf 7449927759) (lf 3506547))) (node (node (node (lf 12013707411) (lf 16644186232) (lf 12013707411) (lf 12013707411)) (lf 105016045559963) (lf 188021991850006) (lf 141304224653533)) (node (node (lf 6241624093) (lf 2080954) (lf 6241624093) (lf 6241624093)) (lf 35738356260913) (lf 9298167940976811344028) (lf 3162383)) (node (lf 57727649128457) (lf 1468229558850879559) (lf 125909316706469) (lf 3211601)) (node (lf 103916265447573) (lf 6376005711) (lf 17248919729) (lf 3473789)))) (node (node (node (node (lf 1368199) (lf 16912523388) (lf 1368199) (lf 1368199)) (lf 105015642742935) (lf 12396644407632502292496) (lf 1126035161941164210)) (node (node (lf 810733704834072708) (lf 100066832859176) (lf 810733704834072708) (lf 810733704834072708)) (lf 139101174472891) (lf 138003542139035) (lf 140203773386943)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (lf 141300197728433) (lf 1144037465621479630) (lf 3277089)) (node (lf 11879686309) (lf 119310502125705) (lf 1108012517094375590) (lf 3277149))) (node (node (node (lf 1417373) (lf 16644104312) (lf 1417373) (lf 1417373)) (lf 66524279136297) (lf 14295916691) (lf 136905775325369)) (node (node (lf 13745439023113) (lf 116560312827956) (lf 13745439023113) (lf 13745439023113)) (lf 9298023808193998979228) (lf 68725718605853) (lf 141304358772929)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 15235375299) (lf 123710025179345) (lf 3408183)) (node (lf 11879702701) (lf 120410282221763) (lf 7315693645) (lf 3424615))) (node (node (node (lf 927837191354318982) (lf 13422960712) (lf 927837191354318982) (lf 927837191354318982)) (lf 136902151184567) (lf 121510330671253) (lf 16846119099)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866551) (lf 121510733455517) (lf 3482023)) (node (lf 810742502202318980) (lf 125907840344261) (lf 15504023779) (lf 3547567)) (node (lf 1482805) (lf 14832738507) (lf 17114718415) (lf 3408249))) (node (node (node (lf 14161207443) (lf 2080913) (lf 14161207443) (lf 14161207443)) (lf 1126004373065261234) (lf 136903762026697) (lf 1153060609606910172)) (node (node (lf 14832345243) (lf 123158187999296) (lf 14832345243) (lf 14832345243)) (lf 11806208975238779568176) (lf 1826911) (lf 3293455)) (node (lf 1333122668064743432) (lf 127007486173379) (lf 125909249589412) (lf 3375445)) (node (lf 846777897163571348) (lf 7449862223) (lf 130857723101360) (lf 1106053))))) (node (node (node (node (node (lf 1597573) (lf 12080685108) (lf 1597573) (lf 1597573)) (lf 170428463513655) (lf 13893198023) (lf 24831279186)) (node (node (lf 29139004497941) (lf 12885426200) (lf 29139004497941) (lf 29139004497941)) (lf 1548349) (lf 136354006204616) (lf 141304358985919)) (node (node (lf 14832345237) (lf 17047224384) (lf 14832345237) (lf 14832345237)) (lf 106115691421873) (lf 6510338079) (lf 3211543)) (node (lf 92919941079177) (lf 44535120453701) (lf 196819964199015) (lf 3539285))) (node (node (node (lf 756683911430455428) (lf 11275395112) (lf 756683911430455428) (lf 756683911430455428)) (lf 9076653869361651826838) (lf 123709085556937) (lf 17114783927)) (node (node (lf 30238650343447) (lf 119858042454056) (lf 30238650343447) (lf 30238650343447)) (lf 139100906021021) (lf 9224371956933029609626) (lf 9445881518900173848766)) (node (node (lf 10671579287) (lf 123159932829786) (lf 10671579287) (lf 10671579287)) (lf 9445602264933595480224) (lf 1843297) (lf 3506473)) (node (lf 15906349229) (lf 7969930299079227113608) (lf 57731273498665) (lf 3440993))) (node (node (node (lf 647185) (lf 11274616849) (lf 647185) (lf 647185)) (lf 31339638497305) (lf 51132995624981) (lf 136905708208312)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (lf 106115691405495) (lf 68725987057693) (lf 17249050817)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 55531042054213) (lf 141302345474265) (lf 3178813)) (node (lf 11879686313) (lf 5436448843) (lf 15906676909) (lf 3457387))) (node (node (node (lf 663569) (lf 15033171985) (lf 663569) (lf 663569)) (lf 136902151184553) (lf 990909030104334484) (lf 1711436586065690684)) (node (node (lf 1946378261) (lf 14228602964) (lf 1946378261) (lf 1946378261)) (lf 7084410014100092207262) (lf 123709890928797) (lf 3227913)) (node (lf 127005338443943) (lf 8412670170696942895236) (lf 59930430971973) (lf 3375433)) (node (lf 1387141674337476628) (lf 14832738501) (lf 17248936173) (lf 3539321)))) (node (node (node (node (lf 106662426886276) (lf 13422862408) (lf 106662426886276) (lf 106662426886276)) (lf 105015777091763) (lf 16040714439) (lf 2023603)) (node (node (lf 1243022086335823893) (lf 15033171992) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 68723570810909) (lf 104575551798932480008470554) (lf 141304358887647)) (node (node (lf 2214846491) (lf 125357748158536) (lf 2214846491) (lf 2214846491)) (lf 141300197744825) (lf 123710025195727) (lf 3473689)) (node (lf 101716705222793) (lf 12101532526851584983048) (lf 131407143526599) (lf 3473751))) (node (node (node (lf 147339658625040) (lf 12886007872) (lf 147339658625040) (lf 147339658625040)) (lf 31339772813353) (lf 8265082710607389065360) (lf 25233924200)) (node (node (lf 1252030385236410391) (lf 136350717116456) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 139101174472877) (lf 53332555817045) (lf 141304359002337)) (node (node (lf 14966579351) (lf 138553095848026) (lf 14966579351) (lf 14966579351)) (lf 13624713411) (lf 12986944728738600452128) (lf 3375413)) (node (lf 12819226791) (lf 972891882211803272) (lf 66527500738633) (lf 3391845))) (node (node (node (lf 1695889) (lf 12214255633) (lf 1695889) (lf 1695889)) (lf 66524816023593) (lf 1531274456545771540) (lf 8389615707)) (node (node (lf 120407194837147) (lf 105565330604086) (lf 120407194837147) (lf 120407194837147)) (lf 106115691372719) (lf 105181121517887267174711324) (lf 141303956119745)) (node (node (lf 1008894837821505680) (lf 17047715964) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 112713432342723) (lf 123709622460577) (lf 3277119)) (node (lf 12282405043) (lf 6241787981) (lf 139104127590573) (lf 3391859))) (node (node (node (lf 1712273) (lf 15435874321) (lf 1712273) (lf 1712273)) (lf 1116998273120780456) (lf 188022797254726) (lf 1711436585126035516)) (node (node (lf 6241394717) (lf 15436562534) (lf 6241394717) (lf 6241394717)) (lf 9371810785588483047582) (lf 139103053717661) (lf 3260685)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 195720318328900) (lf 3539273)) (node (lf 103915996995733) (lf 1695823) (lf 17248936113) (lf 3391869)))) (node (node (node (node (lf 1613957) (lf 15301910628) (lf 1613957) (lf 1613957)) (lf 101717107859607) (lf 53331750412361) (lf 1859795)) (node (node (lf 117108525670547) (lf 16912449560) (lf 117108525670547) (lf 117108525670547)) (lf 106115557187765) (lf 122610379350219) (lf 140204578824383)) (node (node (lf 4228112411) (lf 17047289928) (lf 4228112411) (lf 4228112411)) (lf 106115557171377) (lf 140202833862815) (lf 3195163)) (node (lf 828755251310133384) (lf 119310502125765) (lf 1108016365720846534) (lf 3391835))) (node (node (node (lf 1286277) (lf 15033491552) (lf 1286277) (lf 1286277)) (lf 35737953558553) (lf 745555) (lf 206716307046456)) (node (node (lf 100066162565254) (lf 12483723316) (lf 100066162565254) (lf 100066162565254)) (lf 7084401006900703232156) (lf 68725718605909) (lf 141304358969537)) (node (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 14161600707) (lf 123710025212113) (lf 3506485)) (node (lf 1450033) (lf 1486237360290627659) (lf 1630370142700273738) (lf 3539301))) (node (node (node (lf 1433759) (lf 12885426193) (lf 1433759) (lf 1433759)) (lf 101717107974313) (lf 121510599237829) (lf 16980598971)) (node (node (lf 102815008776339) (lf 123157516910646) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117023) (lf 123709890977949) (lf 3350935)) (node (lf 125905692598437) (lf 125907840311491) (lf 9445746397716005126304) (lf 3408193)) (node (lf 12282388627) (lf 7315628109) (lf 17114718439) (lf 3539315))) (node (node (node (lf 14161191059) (lf 16912449553) (lf 14161191059) (lf 14161191059)) (lf 103916399648923) (lf 188022797156374) (lf 141304224653501)) (node (node (lf 10805813403) (lf 109964048269376) (lf 10805813403) (lf 10805813403)) (lf 35738356260897) (lf 9298167940976811278492) (lf 3211535)) (node (lf 1333096279248805896) (lf 113812943986883) (lf 130307497435301) (lf 3244369)) (node (lf 101716973625493) (lf 6375989323) (lf 15906513073) (lf 3506557)))) (node (node (node (node (lf 1630343) (lf 2080901) (lf 1630343) (lf 1630343)) (lf 7010591510958326464662) (lf 114912858317001) (lf 17114800375)) (node (node (lf 954848892909928580) (lf 12483625000) (lf 954848892909928580) (lf 954848892909928580)) (lf 103916399665325) (lf 122610245001371) (lf 9445881521099734106334)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (lf 106115288670369) (lf 1008928926708908190) (lf 3375401)) (node (lf 12685025453) (lf 119311039013061) (lf 1108016365720617126) (lf 3318163))) (node (node (node (lf 1679517) (lf 16912539772) (lf 1679517) (lf 1679517)) (lf 66524279136281) (lf 14698569923) (lf 141303956054201)) (node (node (lf 10330428900450345598996) (lf 119858847760436) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1564735) (lf 53332555767885) (lf 17249050873)) (node (node (lf 53330676293661) (lf 136354743648356) (lf 53330676293661) (lf 53330676293661)) (lf 8338874188302428700867) (lf 123710025179297) (lf 3424567)) (node (lf 106114751783081) (lf 120410416439491) (lf 8389501005) (lf 3457383))) (node (node (node (lf 1187857) (lf 14227767313) (lf 1187857) (lf 1187857)) (lf 136901614297257) (lf 990910679573217476) (lf 1144052860663316666)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866543) (lf 139103053766861) (lf 3514795)) (node (lf 1026915284316102788) (lf 125908377215173) (lf 15369789635) (lf 3178821)) (node (lf 1387141674337476628) (lf 15906480331) (lf 17114718383) (lf 3424633))) (node (node (node (lf 12013756563) (lf 11274616856) (lf 12013756563) (lf 12013756563)) (lf 9224227824150620029082) (lf 136904298930377) (lf 1153060609606910140)) (node (node (lf 10805813397) (lf 125357211287616) (lf 10805813397) (lf 10805813397)) (lf 11806208975238779568160) (lf 6510338139) (lf 3326223)) (node (lf 10920940896786848227336) (lf 927851487757353094) (lf 1062975421309026468) (lf 3391829)) (node (lf 828761849185206420) (lf 14027448523) (lf 1153052362329948336) (lf 1089553))))) (node (node (node (node (node (lf 1204359) (lf 12214902838) (lf 1204359) (lf 1204359)) (lf 1396149973103861782) (lf 14966972619) (lf 2056439)) (node (node (lf 46731190542357) (lf 13422362648) (lf 46731190542357) (lf 46731190542357)) (lf 35738221977629) (lf 136354476007624) (lf 141304358953199)) (node (node (lf 14832607389) (lf 116561655005256) (lf 14832607389) (lf 14832607389)) (lf 106115691421857) (lf 6376087631) (lf 3375385)) (node (lf 101716705222823) (lf 40136939708425) (lf 196819561537606) (lf 3359063))) (node (node (node (lf 900799099506311300) (lf 12080701492) (lf 900799099506311300) (lf 900799099506311300)) (lf 9076653868811560468630) (lf 14027432137) (lf 16577781943)) (node (node (lf 2080579607) (lf 123156577386536) (lf 2080579607) (lf 2080579607)) (lf 106115557138605) (lf 9224362949183415074970) (lf 9408965512754617893054)) (node (node (lf 12819095707) (lf 125358956118106) (lf 12819095707) (lf 12819095707)) (lf 9445602264933327044768) (lf 1585320401457348688) (lf 3522857)) (node (lf 11879702695) (lf 936859236700815496) (lf 66527500755017) (lf 3490145))) (node (node (node (lf 148439304486928) (lf 11275477032) (lf 148439304486928) (lf 148439304486928)) (lf 66524279119913) (lf 46734814781461) (lf 140754200232120)) (node (node (lf 155033153011739) (lf 138550545711156) (lf 155033153011739) (lf 155033153011739)) (lf 106115691405487) (lf 68725718556749) (lf 141304224555201)) (node (node (lf 123708011454623) (lf 17047535718) (lf 123708011454623) (lf 123708011454623)) (lf 55531042086981) (lf 123709890961569) (lf 3277117)) (node (lf 12953460909) (lf 5167996997) (lf 16980484301) (lf 3285391))) (node (node (node (lf 1187977) (lf 15033573472) (lf 1187977) (lf 1187977)) (lf 864792845495992488) (lf 990910679573102740) (lf 1711436586065559612)) (node (node (lf 4093878299) (lf 14631256154) (lf 4093878299) (lf 4093878299)) (lf 9371810785588751548590) (lf 139103322218701) (lf 3178765)) (node (lf 127005875314855) (lf 8412670172895966150788) (lf 1603340847951945796) (lf 3408201)) (node (lf 103916265447603) (lf 15906480325) (lf 16040960209) (lf 3187075)))) (node (node (node (node (lf 1122437) (lf 14228168788) (lf 1122437) (lf 1122437)) (lf 101717107957927) (lf 16040845519) (lf 2056419)) (node (node (lf 1243039678521868309) (lf 15301640216) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1423172670715232284) (lf 104576584825608357357961242) (lf 141304358887615)) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (lf 106115691323553) (lf 140202833862875) (lf 3490073)) (node (lf 6789194545579406164104) (lf 12101532530700077023240) (lf 131407143526567) (lf 3490135))) (node (node (node (lf 1286289) (lf 13422878792) (lf 1286289) (lf 1286289)) (lf 31339772813337) (lf 1728595) (lf 206716307046456)) (node (node (lf 100615985488019) (lf 138549740404776) (lf 100615985488019) (lf 100615985488019)) (lf 139101174472861) (lf 53332555817037) (lf 141304359002305)) (node (node (lf 14966841503) (lf 17047437402) (lf 14966841503) (lf 14966841503)) (lf 14161584323) (lf 1585320401457250336) (lf 3391797)) (node (lf 16040452263) (lf 1663051) (lf 66527500738601) (lf 3424613))) (node (node (node (lf 1302663) (lf 12215001142) (lf 1302663) (lf 1302663)) (lf 66524816023577) (lf 1531270608053633044) (lf 1007707)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 106115691372703) (lf 123709890978005) (lf 17248821441)) (node (lf 1008911880453079184) (lf 117111478853827) (lf 9445746397716005191888) (lf 3309887)) (node (lf 12550840499) (lf 7315529805) (lf 1135037413527748780) (lf 3424627))) (node (node (node (lf 10134659219) (lf 15436226662) (lf 10134659219) (lf 10134659219)) (lf 1116998273120764072) (lf 1540282755110715414) (lf 139105067180253)) (node (node (lf 4093878293) (lf 16644522104) (lf 4093878293) (lf 4093878293)) (lf 9371806279240076607646) (lf 9298167940976811344076) (lf 3293453)) (node (lf 1035927981531652230) (lf 6912811079) (lf 130307497681093) (lf 3162443)) (node (lf 99517816152213) (lf 5436465227) (lf 16040730801) (lf 3416479)))) (node (node (node (node (lf 1122439) (lf 15436128358) (lf 1122439) (lf 1122439)) (lf 105015642841255) (lf 53331750395977) (lf 1859763)) (node (node (lf 117110136283283) (lf 2080792) (lf 117110136283283) (lf 117110136283283)) (lf 106115557187757) (lf 138003676373211) (lf 140204310388959)) (node (node (lf 4228112407) (lf 119860995244116) (lf 4228112407) (lf 4228112407)) (lf 106115557171361) (lf 140202699612367) (lf 3244315)) (node (lf 828759099802173576) (lf 119311039013063) (lf 1108016365720846502) (lf 3440987))) (node (node (node (lf 1417349) (lf 15301927012) (lf 1417349) (lf 1417349)) (lf 66524816023607) (lf 14698586323) (lf 141303956299993)) (node (node (lf 819742003734659206) (lf 105565196386356) (lf 819742003734659206) (lf 819742003734659206)) (lf 9298023808194401632412) (lf 51133398294557) (lf 17249067233)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 15235342531) (lf 141302345490653) (lf 3522869)) (node (lf 167129056083984) (lf 113813212455107) (lf 1941613) (lf 3359079))) (node (node (node (lf 1695903) (lf 12886089792) (lf 1695903) (lf 1695903)) (lf 136901614297269) (lf 121510599237781) (lf 17114816731)) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (lf 105015911309487) (lf 121510733455565) (lf 3416479)) (node (lf 125906229469349) (lf 125908377182403) (lf 9445746397715736690848) (lf 3440961)) (node (lf 12550824083) (lf 14027432139) (lf 16040911055) (lf 3252619))) (node (node (node (lf 10403111059) (lf 16912621692) (lf 10403111059) (lf 10403111059)) (lf 105015911276699) (lf 123709622493385) (lf 141304224522429)) (node (node (lf 10537361557) (lf 116561118134336) (lf 10537361557) (lf 10537361557)) (lf 35738356162593) (lf 9298154428528259072156) (lf 3244303)) (node (lf 1333122668064800809) (lf 127007083520195) (lf 129757741859012) (lf 3260753)) (node (lf 103915996881045) (lf 6375989319) (lf 140753462198480) (lf 3539325)))) (node (node (node (node (lf 40134926082057) (lf 1105937) (lf 40134926082057) (lf 40134926082057)) (lf 9076653869361651925158) (lf 14027448525) (lf 16712130791)) (node (node (lf 954862087049461892) (lf 105564391079976) (lf 954862087049461892) (lf 954862087049461892)) (lf 103916399665309) (lf 9224371956933029675210) (lf 9445881521099734106302)) (node (node (lf 10805829783) (lf 136353669906516) (lf 10805829783) (lf 10805829783)) (lf 7121298999747529801888) (lf 1144037465621479582) (lf 3408169)) (node (lf 15906250925) (lf 119310502109321) (lf 9076870067985174806694) (lf 3342687))) (node (node (node (lf 1679533) (lf 2080903) (lf 1679533) (lf 1679533)) (lf 35737953542185) (lf 14698569875) (lf 140754200477912)) (node (node (lf 10330428896601853558792) (lf 123157382692916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35738356211743) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 53330676293657) (lf 138553766936676) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 141302345490641) (lf 3473719)) (node (lf 11879702697) (lf 113263389532354) (lf 68726792429645) (lf 3506535))) (node (node (node (lf 139273) (lf 14228267092) (lf 139273) (lf 139273)) (lf 106115288703145) (lf 8117540287063797563540) (lf 2072701)) (node (node (lf 981871590655615122) (lf 17047142454) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866527) (lf 139103053766813) (lf 3547567)) (node (lf 1026919682362613892) (lf 125908377247941) (lf 15504007363) (lf 3195205)) (node (lf 169328817668149) (lf 14027432133) (lf 140203773452495) (lf 3449251))) (node (node (node (lf 14161240211) (lf 12080021528) (lf 14161240211) (lf 14161240211)) (lf 1126004373065261210) (lf 1117015867454554312) (lf 1153060609606779068)) (node (node (lf 12684894365) (lf 126456722931776) (lf 12684894365) (lf 12684894365)) (lf 11806208975238511067168) (lf 53332690034767) (lf 3195157)) (node (lf 10920940896786848227336) (lf 1035937878814244998) (lf 129757741613220) (lf 3424597)) (node (lf 846776247694688404) (lf 14027448519) (lf 140753461969072) (lf 1187973))))) (node (node (node (node (node (lf 1597575) (lf 1523845) (lf 1597575) (lf 1597575)) (lf 170428060852246) (lf 16040714443) (lf 2023651)) (node (node (lf 46732801155093) (lf 14227767320) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311925) (lf 1794139) (lf 141304358953183)) (node (node (lf 8117414157133615939732) (lf 119860189937736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691389105) (lf 6376087583) (lf 3408153)) (node (lf 101716168335497) (lf 12101532530700077023300) (lf 1612349146718330950) (lf 3408215))) (node (node (node (lf 237585) (lf 12214919222) (lf 237585) (lf 237585)) (lf 1515577) (lf 15101206733) (lf 1144050661371723958)) (node (node (lf 3691192343) (lf 125355600674856) (lf 3691192343) (lf 3691192343)) (lf 106115557138589) (lf 9224371956382669815962) (lf 141304359002361)) (node (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (lf 9445602263833815416992) (lf 12986944728738600452128) (lf 3178801)) (node (lf 12819243183) (lf 972888033719779464) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 1302673) (lf 12080021521) (lf 1302673) (lf 1302673)) (lf 66524279119897) (lf 51132995510293) (lf 2056315)) (node (node (lf 87421711769747) (lf 17047126068) (lf 87421711769747) (lf 87421711769747)) (lf 106115691405471) (lf 68725718556701) (lf 17249018081)) (node (node (lf 123708011454621) (lf 138555109113976) (lf 123708011454621) (lf 123708011454621)) (lf 1459221259950293061) (lf 141302345474257) (lf 3309885)) (node (lf 12953460905) (lf 7315497035) (lf 16980484269) (lf 3482023))) (node (node (node (lf 1319057) (lf 15301640209) (lf 1319057) (lf 1319057)) (lf 1116998273120780468) (lf 5570617367) (lf 14020088513050138345532)) (node (node (lf 2214830101) (lf 15033909344) (lf 2214830101) (lf 2214830101)) (lf 9371810785588751548574) (lf 139103322218653) (lf 3195149)) (node (lf 127005875364007) (lf 1630279) (lf 195720318353509) (lf 3457353)) (node (lf 101716973740197) (lf 15906611405) (lf 16040960177) (lf 3219847)))) (node (node (node (node (lf 1220741) (lf 14630821978) (lf 1220741) (lf 1220741)) (lf 105015777091751) (lf 8781650092566125297862) (lf 2056403)) (node (node (lf 1243039680132513813) (lf 15435874328) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1423205656265465884) (lf 104576584825608357357895706) (lf 141304358756543)) (node (node (lf 4228128799) (lf 136352864600136) (lf 4228128799) (lf 4228128799)) (lf 141300197744817) (lf 123710025195679) (lf 3522841)) (node (lf 828759099802173604) (lf 12101532530700077006856) (lf 131407143297191) (lf 3539287))) (node (node (node (lf 1417361) (lf 14228185172) (lf 1417361) (lf 1417361)) (lf 66524279136309) (lf 696403) (lf 25233924152)) (node (node (lf 86871553228934) (lf 17047027752) (lf 86871553228934) (lf 86871553228934)) (lf 139100905971885) (lf 68725987057755) (lf 17249067257)) (node (node (lf 8191210140627843104918) (lf 125359358771296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15235326147) (lf 1585320401323032608) (lf 3424565)) (node (lf 16040583343) (lf 6107537483) (lf 57731139051561) (lf 3457381))) (node (node (node (lf 1433735) (lf 1523729) (lf 1433735) (lf 1433735)) (lf 66524279021593) (lf 1531274456545656852) (lf 17114833147)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 140200686117047) (lf 123709890977997) (lf 9482770506747171569856)) (node (lf 1008911880453062800) (lf 125907571876035) (lf 8302034753247350751392) (lf 3350935)) (node (lf 12148170899) (lf 6241755205) (lf 1957999) (lf 3473779))) (node (node (node (lf 10403094675) (lf 16643981329) (lf 10403094675) (lf 10403094675)) (lf 105016045559987) (lf 188022797254678) (lf 139105067180221)) (node (node (lf 6241361941) (lf 16912957564) (lf 6241361941) (lf 6241361941)) (lf 1581121) (lf 8265136760400524181660) (lf 3326221)) (node (lf 1384489) (lf 6912860231) (lf 130307497681061) (lf 3178833)) (node (lf 103916265447589) (lf 5436465223) (lf 17248919761) (lf 3441021)))) (node (node (node (node (lf 1237127) (lf 16644087928) (lf 1237127) (lf 1237127)) (lf 105015642841239) (lf 12396576851988690042896) (lf 1728691)) (node (node (lf 117110136348821) (lf 98967321215016) (lf 117110136348821) (lf 117110136348821)) (lf 106115557187741) (lf 122610379350171) (lf 140204310257855)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 106115557105825) (lf 140202699612319) (lf 3277083)) (node (lf 828759099802157192) (lf 114912455614601) (lf 1071983720075411622) (lf 3490139))) (node (node (node (lf 1679493) (lf 15436144742) (lf 1679493) (lf 1679493)) (lf 31339772715033) (lf 14295916739) (lf 141303956299961)) (node (node (lf 18143619768341) (lf 109963242962996) (lf 18143619768341) (lf 18143619768341)) (lf 9298010295745849426076) (lf 68725718605901) (lf 17249067201)) (node (node (lf 53330676293663) (lf 17047486560) (lf 53330676293663) (lf 53330676293663)) (lf 14161633475) (lf 123710025212065) (lf 3359031)) (node (lf 167130062790672) (lf 120410416455883) (lf 8389501029) (lf 3408231))) (node (node (node (lf 1695919) (lf 13422362641) (lf 1695919) (lf 1695919)) (lf 106115288719529) (lf 119311307415701) (lf 17114816699)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (lf 105015911309471) (lf 139103053766869) (lf 3449251)) (node (lf 125906229502117) (lf 117111747322053) (lf 9445746396616225063072) (lf 3522881)) (node (lf 837769598330101906) (lf 13758980293) (lf 16040911023) (lf 3375481))) (node (node (node (lf 12013723795) (lf 2080785) (lf 12013723795) (lf 12013723795)) (lf 855787295844221082) (lf 136904298930389) (lf 139104127525053)) (node (node (lf 12684861595) (lf 119859653066816) (lf 12684861595) (lf 12684861595)) (lf 35738221944865) (lf 9298167940976408625308) (lf 3260687)) (node (lf 1333122667527872520) (lf 127007486189767) (lf 129757741858980) (lf 3342673)) (node (lf 846777897163571364) (lf 7449731143) (lf 140753462198448) (lf 3383707)))) (node (node (node (node (lf 1188989885655154697) (lf 1187975) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 9076653869361651925142) (lf 14027448521) (lf 16712130743)) (node (node (lf 954862087519248516) (lf 109962437656616) (lf 954862087519248516) (lf 954862087519248516)) (lf 139100906021045) (lf 8191345281055680184474) (lf 9445881521099733975230)) (node (node (lf 12819112095) (lf 138552693194836) (lf 12819112095) (lf 12819112095)) (lf 9445602264933595545776) (lf 1144037465621381278) (lf 3424553)) (node (lf 12684992677) (lf 119311039013001) (lf 66527500755045) (lf 3375457))) (node (node (node (lf 918828892453732484) (lf 196625) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953542169) (lf 981901281160872082) (lf 140754200477880)) (node (node (lf 10330428900450345598984) (lf 125356405981236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 174826644299806) (lf 53332555767837) (lf 141304224751809)) (node (node (lf 87045020344130017658339344) (lf 17047519332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 46734412161093) (lf 123710025113761) (lf 3506487)) (node (lf 12953460911) (lf 119860593524939) (lf 16980484325) (lf 3539303))) (node (node (node (lf 270353) (lf 14630469649) (lf 270353) (lf 270353)) (lf 136902151184565) (lf 990910679573217428) (lf 68726792364093)) (node (node (lf 1286173) (lf 12886425664) (lf 1286173) (lf 1286173)) (lf 140200551833775) (lf 123709890928845) (lf 3383707)) (node (lf 1026919682631049348) (lf 7822338331541218279556) (lf 126459139875010) (lf 3227973)) (node (lf 1387141674337476628) (lf 14832771277) (lf 140203773452463) (lf 3473785))) (node (node (node (lf 7748434236364146507923) (lf 12214255640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1126003273486450842) (lf 123159866671304) (lf 1139548160517701820)) (node (node (lf 14832378013) (lf 136352327729216) (lf 14832378013) (lf 14832378013)) (lf 11806208974138999439392) (lf 53332690034719) (lf 3227925)) (node (lf 97318121824421) (lf 1035941177349128326) (lf 1892455) (lf 3473749)) (node (lf 846777897163456660) (lf 14966989007) (lf 140753327751344) (lf 1089560))))))
set_option maxRecDepth 524288 in
private def p2452929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ae6017803100d617342ff4ab1922616bc49f42ab855617242e58ab0956f0044009880b0b5216bc40a8813156b15642bc4ab38556171c2e28ab1930600fc557c2ad0cf90aae33c867b0556260a556c243155700740604aa9955224342d788a8955316842d1889e954f04740948322930713744c14aa58bb2107c2fe4aa3859e193c34f4aa186ee164a54fc5d30b2525d607f83e712e92a760e3831e95370d3c2bc4a99848218ba54bc9a10c552a562ff8a93835217d2548c1c1032d2a3e51d862a8ecf1f1c3b34a8d8b6a15d2545c4fb0a512a264f887d8950f067c01f4a8593e2113a4c3c6df130d1e263ee878895071fdc3c24a8193761ea23a5c6f70f8a1d2a53fc1550aed29f61b6858094f7025406c807e94f3097451a4a7784ba282a53ac1cd052607da3cec25d038e0c7237dc79d0da7011436986fa94e71e0c39a81da94e31dec3f687a094df09543214a6d81b20a02535c5c1007d297e154867c8e4b1b74392471f8fba1c7a0f1c1e314be1992534c9f9136d299e1ad857494cb17142ff4a638b8217fa530c5c512e9283631182cf1419297e4ad872e94bb256c3be4a5b86da1612519c2c3146529660b28594946f074416c8a3694af291c38e4a55881617f2529c5dd0d3529460d58058949f1b5c3d14a4d84aa19023a1c743051d292e12f864094931fb43964a478fda1eaa522c9770e35290e3f0870d8f4e1c32520c9bb0f3d28fe26f8a3d86ae116a3a8c7370fee1d4251dc6d70fb51c463f2871094731f6c3ee8754946f195c13d47138fce1c4a51ac1c7064928ce0e8821e9463266c2c24a2f8c1e19e2516c35d007d28ae217844c9453187c0e58255043d1c8636c8720944f180c39587f70f9128962e5803e9447098c31f4a21838e0c8a50fc5d30d39287627486789437199450cc7d9142f1fb43f54a158daa1fac3324a1384be18fa508c9770e55283e32b82c912d128360e58251043d27864f087209417071c1934a09886a133425047358dba1cd2503c263140b071c0ca4a038b7e17fa500c2ab007d27fe3ec89fd8fda1cb40f049fb8396094c11047818db61e024fcc44d13ef1ebc3e3877e93eb07844f9c7810f4e1cca4f8c7ed0ef527be130864293db265439849eb84ba05540c749e98b02279e4dd87d693cb268431849e3895e19921b5c36b0b0127863e387de93bf074c00549dd84b218fa4edc6ad0cf127661ad83aa93af1f7c31849d58db61da24e9c4790c790fe61b7846b07f216024e8c25f139f1b2431f49cd886614141b7846a939709444e349c98ba617f24cfc99f0e59271e1548326938b072c30f82550441270e363863c9383193c35689bf855219ea4dec36f0ba216024ddc7f70f6926e61f1803e936f0d0c2b449b5812a117a3b6c35d08ae07f415382a5007d1d6e32684310c050f161ec89b887670f141d983470eda1f943ad49b38af215dc1f285c3007d26c62bc857707ca0d7a4c6c40b131926be2ef840b00b1269e30e8618931f16dc2d9498d835e01624b8c61b0d5e1a6a342c6470c9224d44d38971131a1a144d389370c9224d432689230c8e2194419881105460a8401f898f0942128c30483b713661a924c7c649126a0a8c4328811054200fc4c68685134e24dc32689230c8e20cc13880d90d4a182424e83b9001526363268923131a034443289a70c9224d43238811135e0a8401f89b10b8a19e24c6c8330c9a248c40889850c9224d449b881110ca191c3268923134e1a14419898d05b6263c25289b50cfe0a8c150803f0772260414049b58c9224d449b86470c9a248c4198865131a0b6c339827c931f263c34e867905460a84304803f07b61292342c9370d0a20cc432864d1246176c4c64685934e24dc32489350c9a248c323886510661a1434689b3080e128c138867c8d0b269c49b8649126a1934491864710ca20444da89af054600fc4db86090d0a12744dcc3db0cf109ce30b8273094126de49b8649126a191c4d649b58c9224d415089af934e192449a864712e1269e49b8649126a1934491864710ca20cc40884db09ba00fc15089a70c1626bc4d989b513621a7a4dac49704f926ce16e82db00b126c632489350d5224da4d7c9a703aa20cc408800b0c2e182c32689230c9224d449b86470a2a0eec2538275135b1aa434f49a78c9224d4326892309b6219440884dd007e0a8432389a704f126ae2248367067a0cea4d3c649126a193449184db10ca204426e803f054224dc323883305ba0b6c02c898d134e1a244d4c5c70cf5269e3248935126e191c4d2c6a91347176434d49a18f56267e3f687d8933b222c04388bc93371f1c3dd4999820a09ea4cbc0d90941265636c87ae9327029c102499188de112c4c4c9890f09263e13d860b0d39263628b851500b1262e36a877b0895262636f8778930f1e142354985887a10ec005498389b600fa4c0c1d5001525fe37986d180561b44373497d8fb21b5439681dc92f7080c4bcc7d712ef1fdc39b49758b8e00fa4b9c7d70dbe1ed42c14971926e1aa433e496f86ce11aa4b6c7b50b0125ae06c800a92d30734149827a92cf1854305895692cb0a1c331496386e625861dd833a92bf1bcc022495d8cc2256e36b87ee92b31f243fb87d692af05942cc495582aa15e24a9c241119525464a788cb048222c24a7c22f046a22d24a6c00f00de03d406d8047007d) (q (ReplayFast.packedGroup 6 0x2840408ba8949b187c5264ba9885e2642248c4a90096011c018802d092213d429084ef0d5614c45d68bb117512ede54187d697532ea44204bb38b6218c25d4c85d0c12185c5d9860f176e2e540408087109207f45dc82270c1e19ec27c82bb0d322ea43c686db0e7e2eec5dec99310992eee01787fd04a616fc0ad4bb790ba182430b8bb30c1e2edc5dcc27b10a12ede3bc86df0f0a13e434c8ba8976b2d344264ba98c26182442e842f00d60194237846b014e0d9c426820f0b3a21b41b68ba8976701a40338641064e21c442a8841049a2ecc5ca8b25964a1dea5d9c081010e07e44244bb1892200c401684ef09ea011c02585210d5619dc5974baf84aa21325d6c047005a01f406e4bab814e11ba5d4c3a910b12e963bc80a70dbe1e142374b9b814e021c2378ba503bd2ae65cd85670f521b7c3da88790c361b642b0806b00d2019401887fd0d5e2d042fe8ab910da173c327858106ce0db442c8479074a21744208365065a021c1978849174f2d3c30c4b93850607725bcc50d0aa51ebe21784488eff13ec29246d990f21b643538b928db321e45d38b7908f22174217856100d601a40328af10ace1ea43d786df0db21ed43bf844d067a0e941b38b410bfa21b42e78580974f2de4420847b10ca158443c861b174e13e427d88610caa1abc5a0863f0d3e21b411382bb0b46211412d8261109a212405381e1142208125d3c8790c362de423c885d085e21042b086af168218fc43682270b46211412d8261109a212405381e108de2e96541872a973f12a42924b7990b22de45cf88789747159c57a87a8973f2e7c5d0c61b0d5e18fa5cfc56100d601a431d8af10bfa159c2e787a90dbe1ed443c8b4117152e7612d8220973716dc5cd88748e5b1cb44204b9b8d762bc25cccae106492e16141867e96af16ac5c3472d970a1cb45ab8b9310e12e5e130863e972b10bc2254b93971a2e463578878971f04d42964b8d8ac22bba5c5ca7d10d92d5e5ab8878963b01a4032822704762c725abc561170e167c5ab4b87952e159a396c8790d521cb443c864f005a1ff45c3867c92b3180c4ac862c95b301ac03285af15b12e2632884d10cf92e1e22a809f0136073c037827f10a12e1639685b50b6e21d457886bb0d822dac33f845509012dee1de84a696d7194c4284b538c9e1aa433d472d96d616dc43a8b510e592c6e32786a90cf11cb65b58b5310e20a0c0408561005e1ff4424824703b6057c39686d50fb22c6c3194b498c9e19e258dc59f169221b458d885496d72d4c438828301022dac424824716ef076c592872c96d70a0c0fa81f116ee159c3d587ad0daa1b5c3ec87ef16f62daa334c4a90c9219a25bdc2a910aa09343184b7780d201942d6819710892d4e141806b00d22ddc5bd85b516a52e0e2af86188eaf2d4442446dd8dba1d5a5c0c9c510992dee1418b770d762dea5bfc5e10bf92dee2b0806b00ca012c40f8031005a1ff45bd885908f2027c04d81f1001218fc1b2861d06fe0e925bdcb790ace1ebc36c873116f618fc5bec61b10f12dee1418081044e07c40ed884896f315845bd4b778102158443a86490b6e2de44328b7710ba11e442c8b690fde1b5c3d6856716f716844368b4110f12dde21784bd16ee112a5bcc47b08ee216442e842f068627e42b54b7794ba19a25bac6570d39256e4ad87ac96e709540e581f696e3167c3154b1b963618c4113823504962dc44264b1b80d201942d68b1b10892dc6422806900ca05940c64b6f84a20c9a5b6c4a908c50d061a0856496d721d45b4c64916c92d9e254833d08c52d962db866296c72d440fe497992f208125b0c1cf00152d7e2dc83450ac92d7635d863e96b702fc5acc7370fee1c12578c06b00d22bc25abcb4110d92d56035806916a71aec2ff4b51853e21425a7c1cd10a12d3616c88509697194c13c4b4980d601a42da85b70bfe1b0c43a438588e20e1405e4b478272020c05d4b45827625fe4bf80449687029c2384b4180d601a4018802f0ba6272459fc5cd0bf12cf6053820692db1fdc4b64b3b84c2065a59cc06900ce09041178af310a928ae0438a2a966f1eec05386d90e7a081a59ac5670b6a1aa459985fa939301ac03486a913912cce2e78582966325f431846e58dca00aa597c06b00d217fa596c4f90aa52cae4db88589653021c0f04b2784822bac56f4b258daa2c8e3ec862e96431fbc36b872f03bd2c7e1648322963b06540b2884c9637065c58cc2270c5d2c5e4208b15885e2c4e043844a9623091c3174b0f8d9a2152586c2bb04f12c2e4fc856496130d9c19e83a4960f1694582c9c910d92c0e3188b018fb22bfe36a87ab0acd2bf61b6846a95f716dc2b34af98c562bde3eb8af58dbe1f243014af395c62132576c62b010e2bb43f04af18b6a17fa577c06915712bb63c0844a95d71fbc36b87db0c5d2ba63308ae78fd61b54572c7d90c552b8e167832495c30b244284adf850e199256ec9730c612b6e04381de95b30e9442c4ad7868615944fb844895ab0cac1eb836495a710d42504a1d8d862b4450085c514392b4633e867b09d62982531c42714c52b3e12b8acd82ca0652500c2ad14012b2e1f083dd0ae92b2612b821c958b2b14563c4e50b9219e2562ca250cf219ec2738a0095870f9c01f84e70b992b061f1835e957f0f8c1b24abd8bae17f255dc5d310d9) (ReplayFast.packedGroup 6 0x19d4017802d0dbe2c6635b82b8930b207c3fe89848dbf1abc36f884d0cea0a4c42a887505062c644384c37814e02ea58cc2350952306a36fc67510ea0a0c32b847d0952188c35285cf0d5e21c42e986490cca1fa43f586df0daa1ed43ec8b1910da01a40328049103e08742c1816b0b3e065c0aa8868986b074416c8c338cae09e2618cc03183d1b5e36b872f03b930be23b884117862192614c7e90e6f1b7c39b8206984312a460f4c1d8d6601a403382cf04b20c9260ac64910e9301e0e682809797192456f447d89f2301c23e86af10e21adc42a84a90a6a2f2c4324a41946e214223ecc15180e11f427c84a9183a2154610884d185221c4311806b00d218f431f85fd08f211dc12d85cf0ba6210442c8865108a21b409e836d0b5214a45208580985321d403580690c9217fc2da86610fd61b543ec8bd30c5d3086254847d180e305460e885509f230846148870985b1f6436a87eb185719243304c2990ea192411a806b00d217fc2da8c2795d61982610c61b1842174c436863d08f211dc420885910ca029c09e836d0a5211cc612ca830f3d308e2948a410b09308603580690bf930765708c1d109a21d40348067064a0c8c1138283183e1fa436f8737167a210260fc6490cc9307643a806900ce0b3c1928323044e09641418871183718bc60cc7d90c92285260bc1d10501305623e804b008e135c270851a98271614608cc0b0f6d303e2378c0d8f0e302e36a8c098f96180a603c47d0096011c28f84cd0a4130163328c038fea1cd40ee4c01839a09ea5ffc06b00ca16ac5dc4bfd8a5219945fdca170f412fe615d820297ef0aec34e4bf58e3e1e8a5f9c09503f92fc60e6827897df2f6c30c4bed80d601a42fe86710bf12fae03580690d7617f25f1c7dd0e752c963ee87b893db07744f689b6963b2bd43bc4a03940621a24e5cb2508951f2631887d70dbe1f243ad477b80d2019c1138235138e215234bc24d0c5d12460348067139511f643c8031005a11f427b850d09e911f6248885d085e13e4254804b008e207c3fe8b1d0a36124c24b847d0c0e182c30d86870c461a5c438884d0ef601a40338b19064a21544d5c2350c5d1dee3eb87d913561b7c36a87850ef611bc5ca80a1010201fc005447d89f22f8c23e49ab885e1f5c3ec86df0daa1e143bd89ab08d52f8e2548be297d31a9c31f4be78b7e15da5f2c02f0ffa05625f1c85d10822f8c5a7884897c710bc58b87790dbe1e145d58be1909a2f560e88850979b029c5d58bad840e2e663c689918f4e1cfa23ec49117aa1864023804b163a146c24b899109f212a440f87fd08fa2eb45e6855b00161204023881f005a1ff45cc825f04b202cc04f807e97331ab4034806717312f36436885d09f212a45e64bdb8012157a5d6c619168315645a046d98f0e1fb43e5447d8c322174023881f10aa11f443886a717b615645d688690e5a1b6403f863f108202cc043825510912f6e42e8865085e012c40f8bdb0ab60dfc23f806b00ca21041d2813d067a11245efc77b0daa2f763d0852897b721b442e8bcd90d22f645e6885897b310bc1b6834308d626242244bcd80d601945dd8335065e0e925ddc06b00ca012c40f80310ffa0dfc1b283a496131a9c2d1863f108a09845dd86d888fb215442e806900ca18a423e8b09153218bc3158849044e092c11a8845109a065c0ca815502ca2f32584c42f00d601943eb87d90dbe1b543c2877b08d62c242244bad903e1ff42ae800a963b2f54248885d085e13e4254806b00ca14c45d68b1d10e221545e9862f0fae1f6436f86d50f0a1dec2358b9508920d9c19e83a3108221645d5808706da0d0c426884910da21a43118bd78396156430c4bd58096011c018802d092a13d4327852097a709344204bd18bfa17fc2e985bf179b21b42cf8868963b2f3442e8bad10e213e4254884117a201a4032862f044e091c1278849108a2c740cb886d02aa2dc44344bd1885e01a403387d70fb21b7c36a87850ef62eac5ca884d010e21241288bcf864a0b0c4284991979a21745d68871132210bc27c84a90096011c432851f179621544208af30c5e1f5c3ec86df0daa1e143bd8bab172a21340438a0d10912bce0348067044e08ec5794bcd975a21c427c84a90096011c018802d0a6a219428f84f70d5a21545e5c8411793093409e862f0a52293e52787da975b012c0238031005a2eb429a851f0d4e13da5d6cbad16fa19025d6cbad0a6a2f125e3c869067a15a25e2cb7d0c792eb642e842f09f212a40258047006200b4432851f09ee1a9c5d68849149a097c426884110aa2f0e053813d08de2ec63c286df0f3e14a25d6c85d108210bc0438b950ef21dec36f86d50f0a1e8423780a7109a096442a8ba9827a14a24c8c85d09f212a40258047103e00c401680a11322219428f84f7175221c4353861b175a19044248227108202cc0438259172a21543bd813d0daa1c1c05d4ba981422ea40408bb11777212404388409323217425484f90a6a2eb442480a1085e210404389908db7081c39f86db0f1a11ba5d6c047103e2eb45d88871149a02ca5d8c0a1085e011c40f846f0f0a1b7c3bc87d7089202cc19e8bb1039e21045dd8bbf10b20d0c43481fb02aa21145e0c24f17652efe035806507552eee0358065044e094c31888450b622ee61d588589763011c40f80ae975b))) (q (ReplayFast.packedGroup 6 0x68c07b83c5007d088e173805305c9086e111860b043529663128a5899ab16941b6862b176e11ca669c7ef0f46130c33280e90a5133461bd83fd081617e2667c2d7131933364be862e999713ac274803e99931394273803e998f140429683ef08d5331601d803d0565330e2cf87bb8f7618b2660c1fb03ee040404d4cbf8caa32f632c88f0997724b432b88e4936326c465cc0130af132de1f0842a87070e0c2924a518032294265ac5db19670b6c34e4cb1837a176c2fe4caf801e004c2304cad85c21a7a3adc3430eb615944ca87ce995720e402c4ca98012320219bc4a109460cdc1de4ca781ee129241bc837102a002a652ca5702f11bc63f286f095030db42d08a8099470cac1de4ca1925211e44834a818b022a042b24c6f801e040453046d98c061b642354b35801e004c2314a3190da21e431084f50caa1eac23e85d318de1a6a3d5c7ab10da21e423e8bc48f7728c43ef47ab8e7621c4434859f00d601a45b887d90fbe1fb43e387ab0f762cd443c4c9f882e32763b78c958fca1bc40224c43889227dc2b44bbd814211c25b0c2d90449257613a80da8f731a9c30d8c628e7713d439d84d710ba316c4368b5510d2257430d87b916122ae24aec73b18b6310a3dcc73b0c36325239dc4f516c2316c436847d0952326c23c884110b221e443a806b00d2195430d86af12e21a7c31f85ff057616d4324895d044e1cec3dc8b8b0b52211412d8bbc993721e464cc61b0d5e18f264bc7ed0fd630263248c7696c321d462d847d00d6019c016803110ba13dc363855508f6210442c886d085e0db403580690092012c2fe85cf0bc2186c31f8b610fda1e1c3db84710b02029c2d4884d04b621125b0c6491811207e3fe881f16c1276623c89d88efb1f743be4c958d7618f262dcb9118b51eb63ee87ac98b701ac0348c5b0bf9264619883bc8e131f74384476993221da2647cadf0452323a649c5a30ad132461618278991f1fbc646cbe30409322e04a81f8938f01a40338227046a08bc42a88490d86271a3a0c7590e8131c619c83bc98d70a6413c4c5d808e00b403d80da98b31ff440f800a93bf1ff440f89de97db072c30c49c98ffa207c5b086188ef71fb463544f588fa01ac033802d00621dec4e484ef18ba13d25e2c6a90ba6188463149c998e22f144e48878978b2f144388c7109c2219462c88690ef62184436859f17da173c21984fb190e30bc42c4c8993361e2a643c06b00ca207c02583a907560d341bf4c858c9a2562640c1d70c312f163bd8c811789320e30e863c99031aec638c47d00d61dec033802d006231c263fc6b510f131f63f78c7b8fba1eb42b34c79943218ca63bc5b70cc131d600e817898d316946344c7380ea09da62cc47d00d61dec033802d00623164638c4f30aaa21e4637c68910a131b6363887098d71fac3304c6993b2216262ccc5917d9319e2198afc98cb055442449d980d601944ec4c638c9e1a6a630c62b18bf2a242244c5d8d8215525aac5bf16a9316662c8c5b8ba621e262cc5bf00d601a4024804b18af178435485fe989b00740be47b58ab225523c2ca7308951dee3c2854310c211f40168031095210cc3bd887108ee11ec42e84f510b23134434834308921de43fb87b510f2186c327869b0b9e174c436836d16121602626cc4d10f11b7e36f878c98ab187c628c2550c7d31363c2877b10e22104018802d08ee13d442e854308fa12a430d864f0d3e0aec6288c1d109a314c424822d1899314e034806704be271a628c7850a8600c4016877b10e211dc27a864f08fa186c34f82bb10822174254885510a20b644268233189a212414f8c4f8b7e19ea626c0a7010e2e5410289e992ee1de23bdc7850a8611f4016803110f227a427a864f0ef621345a6c6230f972d3434f477b90f21dec31787d90fda1f2c430864d0866180a59cc4690b091dee1138b390ef6212237ac6f50089312e3f687cb0eb527a643c87850a8611d44f44b8b8b9e174c5c549e990b201ac03489e90bf931260538c4786da11c24f4c5cf0ba621b4351c5a506da27a431546a18d4218143514c4581c603125e9c8410923093411d824710aa2134248884895e72bcc42a47db97a621523c2c861005a00c427784f310ca11f4254878510e210cc27d87db10f1310e5f68049009617823edc64f0d4e186c3ed869e985f0db45e8c46b0f161f1c5dac7bb0b011f6e3ed8c2f17692a8e2df8b52940701ac0348bd08fb72b8442a478590f22104432847d0952280c3eb87f70f0a1f6c3ee87a3086613ec5d58529109a04f43118aa294071aa4035806917da174c4368b711405293e09e8529149e18ca551c7a510a925ae2d289c910d91e963568aa28dbf1e9c39f82048dab1e9c3d24689806200b434486b509e51a2635a88750dbe0b6442682c910aa1a2415d8657095200c4016886509ee10d44b58619039a212414382290c9219943f586d50ea60bec09e8840988318bc438496b8dbe0b6442682c910aa1a3432b847d12e221c411a862f10ea185432b84a9103e1ff43ec86d50fd6192433086650b6e0a0c434855b12d609fa61fc00901b22dea36fc6af0dbd306e601866a8dbf1b7c43886a90d6e21d442a8657095209e40e881cd109a21244a78287183530f63058278987707e461cc1fd02aa09aa58cc3550ae91b7e017802d0cea1b7c0e68b188dbf) (q (ReplayFast.packedGroup 6 0x205c3ee47d590361f523e9c80b0fa51f4640187d08f9f1ffc3e747c590261f123d3c8010f4d1e6e403879a8f27203c3c940598ffa01623a7c7fb0e9d00560068014804700340114025801a009200fc05d003d008602e802080b31fe402c4007800e0162002c00500b1002e417800a8fef20ac00547ed904e002a3f3c83b00151f96419800a8fbb20e400547d5907a002a3e9c82d00151f46412800a8f9f208400547c5906a002a3d3c82300151e6e414800a8f2720c4005474f903a002a027c04f00150136026800a8037006c00540198032002a00ac01500150146028800a802f005c005402b8e9e00aa022c79b00891bbe3e286ee8dd71f1437547758f8a1dd237fc7d50dfd1b8e3ea86e28dfb1f9c37e47498fca1d2237cc7dd0df11e463f687928eb31fdc3c8470f8eb21c3a3cbc7a70f2d1e363d3878c8c071f4c30147cd8fa2180a37cc7cd0c051bde3e78602808b1be402246ef8dee0112015c6ef00551bae375802a92f308ec4bc476d80261db24f6c5af13d9352e2ae8b1895af168456b4d498aba15d24bac06712e9334600d8cd097df01ec5f74c3f887a30fa559c6c31565351e23c8c86968f08fc5a34bb58c422ed2667c01b199d34363128d0c99af189466b4bd78c4a2f5a6a1c5a30acd35063548a02935f006c4d741b780c206da0dac061036904fe02f813e934b193c4d2441980c6106220bc063082d09ce3088272931f19244c74d278d7e337253ac25d14e9314e35f8c52996f01ac65b4ac180262b023d2c6230f492afe0098abe86ff006c1bf437b80360dea1bec01b06f90d8e0098362885701ac2154099801e026204ec00f0139026e007809a839301a40e4414980ce05220a6c0670299008e00a8022829f019c0a74025802a00920a5c0670295263600d898c815f005c05740b3802e02ca058c017016105a600c8168816b005c05a435f80260d7a04fc00f013d05b600c816c82d700640b5436580260d921b0c01306c1057e008815e82b700440ad415d802205720acc01102b133be0338cee99470f5c6514cbb997e32ea56ac01315a934360e88cd69a0304f411f82fa99ff041427b8cfd807a0ae24bcc0a712f218ba4c0c9810592248267cc4830a9933de329829912ea0c9a678c40d07fe17f266fc5f7080217fa66ec6531a2d2ed62e98b74930333744c08905176a246c2e98920976b33dc42e880d0b4a168448e8919038e098c364863f063e181c14b8295007e29ac56585fe8f8f049c14047c38f8e1f0a4c0c9211302174c66e4b6599fa18ba0c1c1830749260666e8cf710ba203448d8981176a0a0c14c8297052a247c01f8b65123a167c0e3842519be24625b2c82f10ba098c67f81c7084a0c942ff85c107b60f9c48c864916ca1fbc3ee87cd0c0610b42198915093a103409080590bb624825dac981123633dc42e880d176a24742cf81c712320c8c6788d4119f12ed61318a9c93032ed4467891b19ee1b2448e859f1232349c4c082830526333445c4981923633dc364891d0b3e246466e85e3105e217440689810c1a18442ba8577069e0d640a9800b007e033413b498199ee1b2448e891b0b3e246466e85e3105e21744068d0d0aea15dc4c0835902a600fa66ecd0119ba24146a1891b1a7e24826a2c61d1445350e67b885d101a16942d0891d1232071c2fb826314d60a5c18f4cdd99ba350632b892099ff18145114cdd838e337414a885d101a0a5c01f8d011a5133760e38d0119ee20bc406831f04c6247467f83231236167c2fb8d41123126062ba834f130233740054d27844e08bc693472f8fba1cba67fccff04f1350642e880d14d603cc13e47c18fda1f0269fc62116e934f630d8b7499ff18543058cfe9a770d642be4cfd99fa1f6269cc12704f534de213855292eb19ec4ba867c99f333e419146f3882214b2373c0450de61f9c37385bb005534d6098852e86930d241c74d3389860a2c3324d318cb209e2376c02b0f361bb2697c61704f534b625789149a57152c2ff4d298bee0f842fe4d2794ea22e2692c6c904c6186c31f4d2382420c92690c0a7045a2e661038b9908e5345650b87868fd71fb43f58d130cc533de5da88cf1a2a089c131891d19ee221a68fc147064533de0538cf68e971d2c0224d1d8c0a09e23afc7d50ebd346e1418d198102077a3aec7710fce1d7268bc2990cf534560e38d01176a233c443831f052622e41168283014e341a689c28304f1344659e88869a1f1834686c61504f1342e32584af0cc1342639c82069a0f0774682ca11040d1ba6374802a8de31bc40104d03814e221a680c6b7124133fe4c083750b2531ce0ea8c7299fb1fb43f5866299f701143a582be99f333bc13e4cf78c5a33d639b87d699e70d3c2ba4a7582aa29d25a5c29916952ed65da8623124133c6214814719bd33be08d80f3029533b60a280d7025d33ae1b6858513ce18aa674c65905012ed612b8bb5139e24725dac9210cae095c0e8821d02ca246c51980a119d224142d2836d19aa18ac27c87df0d4a1f1c2e78bb499d3248412b81d1043a0584519882f10ba1adc0e38325154a047402c4ce782460a02672c4331229338e3668ce1885217f266fca6b0bfd3376066827a99b70d642ba46f1808a1bc43704cd988d2081a535c5c314d52fbe03e8bee8ec31f943b04cd782ca0872173c43509ae19f456982e5893a) (ReplayFast.packedGroup 6 0x1de43c189770e1e081417980ba9c5321e440d88f115a2346615082a31a3138963a086029a33332c01f83e50cf11da630f88dd014e19a4682833d0c3a18dc302822710f2206c13187691226081c39c89f11c4a24fc1558e2906b624b449b89211a0f10c42558b128cd3341419e861f11ba18744a286390c12181c113894b1a0e24fc33485b50aee22540538d190ed2244c1ad820712421ce4217808713e2113268cc895067a23740ec822710f2206c4818265050e054c73b81dd12421cac1ad835d06aa2a0c489803f0faa0db45a180930866117c26c892c9a13240c4f4c28703b919a64a58d05067a187c46e86390c12089c4f489130ed2240c1438895014e39dc4908d09050e285c52486691a311da630e894506da341419e861f11ba089c1318895115e029c2d4801d040e1da41c549e99a0e24fc682833d0c3e2374113835b124210bc44a80a7010e081c4f4844c9cef10bc0438a730899341e682833d0c3e237430e82271c4a098c68388949ceb10a41d44e7386520dfa738c4290aad341e053894b12060a1c1138d069c4b251446e8877115e168c64987a90f6626ec4bb87251aa2081c0bc836d06de02a40538e249cdb029c44a4e6981f209fa682c6090c722254734861f11ba029c1138d051cd939be302860b050139b611381e09cd737b41404e698102021c23089209ccf081415e8c949ccb04840a44d178c22345a731c68511cd398643280050fc9397e36883f50232257a72ec16504b6064a72dc287047e1b5a72cc6c913b928b622f8461020a28b272bc5ad0c59395600380169ca7003c00984649ca311dc6c74e4f86ba15d2726c5b50acd392e57a872b03c1392619185490bfd391e0e283229c8b10c42464e4380da0262720c7d90c5938fe0e285fa9c7b1b0433e4e3b810e2c444cfc99f03bd38e605f8e378e1e1e3a71ac6cb1b1d38ce11f8ada9c6310d4266845e9c5f0cc4201837a9c5b139c33e4e298d9611ec713863d0c0e181465c881909ce2aba512c5c91449389e7148e269c57003c009880d09c21192714c06700d611f42ab4e2780ce01ac2aa4e25992a1b8400f4e2380561dda710c61d0c85387e3d18cd31b4e1b9270ecbfb0cc1386e2548b849c3304f417e4e1788b6385619583d706c1384e6f684629c232fec2974e0f86da0e1a706c6e30dd1382e19e8e0988621122703c13b01de14a2702c08108c5380e1218ada9c0310d46bd4dff8c3a187c46b4dfd8866302a6fdc42f08d537e630e88229bef11e46ed4df588060ef2377c6ef093937ce21e81d30c312f9e2ac8be69be300741c54719824e01fa377c127094904fe09f86ef0e3137be29683cb0a5116760b3859c9bdb03d4037809886d3104c1b4838c9bd704f417d4de99092001400387d0816f02dc2944d2d897a34b26f3c55914cd379608a810f017d0e2620983690711132626486eb0f31378e3f986d50a51369e2608da69bc307142ff4ddf882614b26c7c2591b1d37761ad857c9bb70d6c22d4dd986aa116a68ccd1908bd375e1fe85f49bab0d144bf4dd3810a03026e8c6510cfa19ec2e589829b9f26542b34dcd83a61f526e5c05d00c205f26e4c25910fd371e1a1844e9b8b10bc2374dc3885e1be26e0c08903bd36fe09083229b7b001c0028018871f00741c74ca78ab215da172c6510cfa19e417284a085cf194426b867d0cf2068c21a8b3505ce329c2e4803f01ee040425284631aaf10146514ca78ca2135c33e8679034610d459a82e7194e040401f83c5094a01bc6ab4ca7834610d426b8b350ca2117c231847907ca0d8401f832b194d36ee0cf81589b7312fc25d86d09b6f11142b44db593e6113a6d9c08713ea2c4a6d8c5af136d36be435897e9b5b16c44854dab882214926d4c4ad1b4f10542924da582620c8a6d1c2450c5d36862bc8575034205626cfc5bf0be93676565842a930f261c3eb4d9b8fc21b542924d99820a13ba6cbc41312fd277630f89dc8e2b1bfc38a4d958ab218742c94d938b7e15d26c8c5590ae9363e30f86409b1b185410f4d8b8dfe1ba26c4c06300be14b26c3c92f09f62492430c861000e00143c94d85827e1bac38c4d8389760d142244d81922e13ec48a4d7f9afe092c12088969aff227412288b49afb35f411c8245116135f644b822f113135ee49b84fb125935e649984af125135de1cd85f89aeb1f743fb87c50fda26ac6b9ca1916d135c604b82a703f135be05384729adb35b444c824f10fd35b611d823910f535ae2db88d49ad3049c06e4d67926e3596257892c9ac724fc2d688ae9ac304840a54d5f94d600fc1ae857a949f16b45274d5d825602ca6adc40906fd35662db893e9aaf049c06d4d558096011c28f4d538b6e159265cc011197135462c289448a3b004400781fa8a33147402a85189a9f0144026851e9a9b04ac05746db8c021b6a67bc55d0b2530fe0ad81fe96132c2444c823310f52c26124823110fd2b1600081d69567222405388d0907b1184081845a9077073c21c86189073192c47248358f2612bc3f2482b839e20aa419c011001e07fa418c01b00321672417c585105b119c103482b812a20a60fd81f9104f067c0ad482591ca192c330482388f2190a410c61b161120763618cf690331b14562480f8cb230fa3fcc6511565002e406800a8fef20243fb47ed900a1fb23f3c8190fcd1f9640887e48fbb)))) (q (q (ReplayFast.packedGroup 6 0x340088c6b0ba620dc0b685a71002071c0c84ed1956a2052749c0030002181c3108e93106d31ae764800300021f7411786310fb231ac6054e93802600442cf8e929d930b4c00180010c361acc34f84f90f9e2eac3c78741014e000c0008ec90fa208b41034ec98416003c0088ed09d8f000c0008ec91d3a0b4c76388050b9e3b6c76ec6b70d3d3b6e21686010026003c00180010022181c30d86210fba20dc76a842f0866002c3c9846309ae12a43f3862f0fb21f7c50b899b0cc216d42bd88130b3e160a763c0030002145c7634c6b8416000c00086490fce1e6c1648c6a9db3082c00780111daf0aa40fe4ed58416089c1178ed38a3a200a768c25f03f53b3e32b88069d9b0a4c13c4ecb893a20d2764c6551d8f10cc3c94ec5848e38ea75ec003000212a426887930862112a754c6ab18c50f2e1e483cb0f5d039e74382fb01d6039c5ca4e8781e203b45ca4e818a1a1a7a137c5df00b1082e40d820b0fb2285c740420b8006000413787dd04161adc4048e87100a08d47544e8184161ad4408800100061aa43f38ebd0c923a0275ec6171d67000c00084a9097a2cd40054e8184161adc404800100061aa43f38adf1d013ac600080030fce1e4c65cc4330c96302a562c433085e1e4c00584d708c5082e5628cb90c161844105881a9973206c2e78ac5044e000c000826f0fba185400980110ba620dc65c857b10262b762cf8adc9d5b19346fe4cb9800600042e9883704de1f7430a85b51972204c750c59f1605082e00180010d3a0aec10588051d421f3a755c5ad1d653aa6001800104de3a9e31787dc958b2b1440d4e898b6e204a562ce890c22182c7538eab1d623a247538ac51012004c00786170002000c754800b08c612a4657826f0fba184430585d90d3613e4298881117921ffa753c013001e185c00080031d52002c23184a904de1f7474487d10c22182c34e869f1d5a176c2ec84f91022016428b8793086619343e78af5048e2f243eb87f71d4e18c2562c2c9059e2b12759c24516053aa6001800104de1f747548e890fa23acc00080031d121f447548ebd0fae25dc3ef87210fb229247538ec10f4e07741418ec5036605d2762c00300020c7c15d879b03a23b0e10188049d8300340088ea49d4f000c000826f0fba185400680111972204c2d68ea69d7b000c000826f0fba3af43174ebf88520eaa75ec003000209bc3ee8eb3801a00441228ea69d53110400180011d121f444048ea905060a1c3f3879b1d66206a75dc7d91d7310bc6054eb78b5a2c0a75ac12d1d693ace308867d0c1632d4759805905ba1a7c75ac12704f93ace0198037134a3abc28a84ee9d63016465a82df15893abe28889a49d5b1844305869d0d3e176c2ec851300b13aae16e82e115893aa600080031d121f44404826f0fba090471d87ce9d4f2004752c1c7032d3a762ed8e9c9d43000c000826f12f21f72525c6cb14953a462c98e838b32175c0b447fd98fa2592137c60b000600041378e831d2220342178e890fa21f3c04387fd10261b1c31e847b10160d0c4fa844c9d2b1b5c3aa4e918c2e3a3e23b8cae9d073a443ff8001000608b474a4b9b885e2e6a5e6c47b0c7909be137881a92bb04f45ef8b1484df204400080031d0609bc2548807039a07443e8880512ba3a3c406495d9d42089c40381d1100a09bc000800312ba1f9c4088e8309ae1e4c3e7843317993a8e3a082069d430004001895d0fce1a9c305863e9d3f08342cc4e9d8bb20162741c003000213e427d881b1d061e4a74dc2c9100d25761378033006e1974279895d09f2206c741c6af1d053a5e16486b30d3d25761378033006e1974279861709ee32bc23c800300021f3c40587fd1026257441b836d0b423a5a74ccc8915f93a5e7438805191235ba74ace870fd9257640d86110c16185c30a8033000600042e9859306f6015428a84030d4a25742534e838c22182c30b8003006e25c434f85db0bb20ef402c8125094d1ff630a8cb884df3a1c30b8b35101a000400187fd0fce2044402826f10123a0c3ff4e938af2204a741c4bd085e000c00080a7027a3a0c3c18b131d0109be364826f1d233a24401483395ea1fa2137c8110c2e2cd4406800100061ff43f38833097a07640eb826f1036201430b8b35101a18443058e909067201425e86110c16000c00088330fa2075c40d82c91d231a7c27c8e8e9067097c4194e8f8ffe3a362178e8b975626245894e89839a201a3fec7fd10353a1e0e888069d0b101425247fd8c2200d401986a70cfa1ff40e581d113ba0aca3fec6110d4e19f44088617166a20342178003000220143fe88091d0a1f3c053813d17563a0c3c74e858c221a9c33e87fd0c16185c001800109f213ec3dc869f0f2609bc0d784a1024a0b8a741c2330006000438780bb010e3a0640181cd0f351ff600082a90532075a173c7fd0006000405382050e7e1e345d58dc50866002c17387929cff053c0a4853b023e1a7a73ec24f0c5d39ee01d80390b9938a62388c899912161217ac0a706da16a400e8b430f161e3c390870f0e8205ec05f82f50411341619983fd06fd304e15782b1007d26e633d8679055e0ac44dc46378c6e2252543c67b0cf215dc0828a868ed316a460946698f6e161231bc6691a0a187c46e86370c0a089c3b48903014e0cf47148921085e021c73b844d1cf3) (q (ReplayFast.packedGroup 6 0x1d540fe828305ce37ac4044f318006000415d8bb50f353cbe105800f00223cb614f81fc9d87144402c4e938dae200c105800f00060004008879b1d2607f4141829f0fce20d460f8e930dae200c000800305ce2024761879b0416003c00881fd053e1f9c41a88111036195c15d8ef50fde1fcc51d86d50c5e205c30d87cf027a14a427c86af0d3d3cae1418b689d27206c35a8e929e470fe44bf4e93800600047618f230fba1e6c40d86571dea1b5c401820b0026003c0088d690c123a4c0fe8461053e203431887e71e5310bc793c7d91e4b19246054f238002000c3cd881b0cae186c3588d689d873b0c77ac6d71006082c113851c9d871b5c40182e71012082c00780030002004476187390e7a2f8c3a08a4713361d543f1862f102e07ec0fe826105061e9c3e782fb026604f409c88110d8e3afc64188371dea204c7928f2300153c963fd85850b060fdc4af86d1068a324a77ac01300223bd2791ccaf0c1218f2790c4b31e3f192c3324f1d8d76320a78dc4310966112a78cc6c719053c5e16d82789e2b035c1404f13836a0bfa788c285027628e2787c64b15bd3c361148c0284df17741374f0b8ea6285c56f4f09835e0baa36bc6d70ffd35a610580330006000415d869f0f3614346b44e5f84520af405482049b830a146e04a398c5e28e417d4e3b8d821f9a513c6530cfd25f611486df944e077236bc8050002000c173880904521b5c3ee8e5f0002000c1738809100a08a436b87dd1c76204436f84a912fa1e6c32982831c791b7e000800305ce202440282290dae1f7436f880d010e27fc34b46df8006000436b87dd100a0b9c40482290dbe1e4c7758e5f8fce0a1c4bec97d16211b7e1738809100a1b7c40d800100061e6c15d8e3b10221b5c3ee81d91cbe38ac3f3864b15be3c0e50c89aa9cbf195c2438001041600cc6b446df900a0b9c40482291cbe029c21986de9cbf13e440d8e3b10222014001800103b20b9c4048e2b0fce192c647c0a7191d38ae22080350066138471586ab0c9e2cd433e86091d920acc73f869f0aa60b6c16e840100b138ee00180010dae1f7440282e7101208a458887d712ee080c00080031e061f9c36b87dd05ce202471d8bc91cbe002c77584fb0f2538ee00080031e061f9c40282e710121e6c32982bb0dae1f7458887d7150608a410584a91e1220346898e3a9e13000c0008eeb166a1e4c2168f0789f62eaa781c00300021b5c3ee880505ce202458887d914923af611489e89cf30a1c04384bd03be1ccc39787810fde112c3008ade8daf201417388090002000c75e87e7050e39e411486d70fde20d45e54ddf8a02377a75ec2e7101239e440888050452082c01980030002029c72f800b1dd61e4c21984fb08de206c3c7861b0d4e193c3a0820505761a7c3cd8d699ad20a0272fc805014e0b9c404813d04521fec043842f01761c1c38289f112ee2a0c58a82051b8a11c425d84bf1cbd39e640282e7101208a40018001014e3c0c35e8e9b010e39e45cd8f0503be0e1427c84a90e661f4c386847b017604c42a84e799e063a6c0438805014e0b9c40482291e0239e475e4f03900a029c17388090452000c00087e7050e3c0c23b847b101a202c1c2c087085e39dc0ef872b0e662a0c38683849e070b9c404800100061f9c14380350066076415c8805014e08a41058013001e3c0c2548f050016118471886090c1e1e4c3258c8f05761e6c40d827b0d6235a434f4f05810e29ce5398b149e070b9c4048287100a029c1148013001e119440680871736077c27c87330e1a02ec098881b0d621542780c00300020a0c14387e70f361af477fc6530cf90b9e173881a9dfb10c477dc0871c9500de0198013001e00dc2308e53086a13ca77ccc0d17553bde05e8b59040d3bd62bc8ef38c0e18f2777c6c90c893b46777872a96432c843314cfb850612a43324747802600442d38ed08ddb03b417787fb051f0a3c3a386ed07a215a241ac8110002000c67d88349de318bc5db84709ddf25dc59e4db79b6e302a776c013002215f2775c013001e135c774c43508c53b9e3ec8ee594922ca2771cb2910193b8614787458dd61d1276dc6c315393afe009800d1d7e2ada76cc73904053b56001800108f61f3c4058eb1868639da74dc0030002002c23b8e2a942328440ef4cfb8006000425e8eb3086a002a173ce9b05cd0c060fd830103f931ae35b869c85cf1adc000800305ce1f9c4028c6b1db63b643ee8ed50416004c0078ecf0d3a182474986310fb21f5c50b8a831dc62044759879b1d6233ec300842f0cca002c1418463092e09ea67dc0010006188441b8e931daa18c43eb84f919f63b82771c4f900060004286879308662eac3ff4ed98d6634f44034ac58c361a72173c001100a0b9c0018ed90fa208b43ff42e7900a31ac76d80010d5a193c27c800305ce1f74562842d0c121a7415d87cf014e1b7e36f8baa85cf1ab432784f90c361a7415d82c905ce1ffa562c00100062014356864f1db613e46358013001e3b8c15d869d0c423a4c41b86310fae2b1467dca8305de1fec237846b01520dbc67d4ee38d5a193c7708e9b0d393b867498edf92f618b276dcc6b0d6e3a6c3504ec98c12183c34d4ec7815211ba635cc6b1006082c007801103fa0a4c403428d8dd61d141464c6b800600044028e9d1d8e3b3c76487dd00a6) (ReplayFast.packedGroup 6 0x1d9c4cd8a8307f2160c2e78f3f014a159c0bc81750b6a02e40d98dd5172a131c7078e3b0bf53cfe0198813000600043d385a300b20b9c76e82550fba2dc43ef899b0b06173c3eb8a831e7e37127a1c0bb010a375601988130ff637542b44f3f89f20b9c00180011036188c32a8f3f0d493a26009800d1d113b7600180010f9e1e9c1378059191a00cc40987d104da021c4fe87651be21f4c23d8edc9be3168c1b683431be13b76646800300021e9c3e887cf010e27f43b280331026168c76e4f41802600341d54edd8026003470783aa966b133459a4ecf8a4620d2744c429074531ae2188c0a8ddb00cc744426f8066204c001800100b20b9c12c87dd04a21f4464682570f4e3adc5b887d9148e29242cf881b04de1e4c6fe8ccd0c961bb40f0426f85ce0b3c311865504de145c76e426f85ce0b3c3118001041602bc112826f18d53b06799880a80b30b9c7a0805905ce082c40d82cf043e087476086b71d9e1a7434f812b04dd3b06760805897d3291c2b4480788220e9202cc059100d14767a187d880b30004001851d0fba00cc4098be9101a323431787d9148e016440585ab1e8901665f4880d0006000428e87dd191a18bc3eb8a83085e3d34173820b1ea20d9c2388f4f0142205410f822102ce0ddc16b80589ea3004c00683a5074e10a42404f4f991a00cc66188129e9b3d041734e0f8066204c208842910160d0c7074f4b884217d27a4c13d01753d1e2db8b649e8b00cc4db88128a3b0b9c00180010c3e3d14408851d0fce3b5635e863e8a3b3d1440886c7191a20245f4880d1e8a204400080030a3a1f44143803310263b543224f458ffe206c00080030a3a1f44173861f17d220344048c8d04163a4c10f8e790fce1a9c3278d4d0d3d3d0e52389b697d32fa440d4f3d8c3e18fa715c5290f461c7c0bc4be98006000471587cf05ce187c28e87d1101219047618be90fcd3b0e408803310260a1c41a8ec316d13ce616c8b749d8704f4173861f0fe61fd436a86dd1a0214a415d86af1dd9190623b86b10c8138ae00180010fba00cc409851d0fa22024646862f0fb2285c79c80010a3a3cf4173820b0026003c27084630c123b0c10f8d4d1c56206a761c2e710360b8471582df1d853cf600180010fba1f3c28e87d110123234009800d102204f479e862f0fae1f8454186d51e861f9c7758793086613ec5e4846b0a5a12a41b384111ca60e942424f43991a0b9c105828714720aec10f8f418c46206a79ec8110a3a3cf279fc2d90f3526b632789ac9e7b028401988130002000c3e88809191a18bc3ec87d7142e2a0c79a87931e773bac79cc7e71e6f0a1c5b44f35886613ec2374f0f8fce3c3c3c94f3386da330a646c2270006000428e87d10f9e090c11f88011d821fda137c26f19193cc6359863e9e5f12f43d74ef58d7e18fa776c003000213e427d869f0caa1e4a28ec20b0a393b4e173800d00223972759c5ad0c553a7620383bc9bd719244b24d6995d6259201ac1ab02d500ce40d82e70066205c30f80350026004435789dd0c7e15e455a825b0c1a3b4c16f82e10392016474e8cf112e132360d6816a8e8f198c1c7ca170ea500ce01988150022004c55a40339ad220240018001071e1e9c64687470416004c0078011006615ec2da85bf0fce192431687d9142e198c4b2828303fa200a019cd690afe000c000838f0f4e32343a3820b001e004431987d90fc6285c36e8deb100607f43e7881b0506184c303800300021e9c64680331d663b4a019c28310120b9c01a803305760b6416f82e105f60ad402c813d1d5e20426f5c00300020e3c3d38c8d0e8e18cc3ec8a171ad220242bf82e7103637ac309800300023b4c3548eb3050e1f9a769c60d0c0e0b9c105869d0d3e3a742ed812b02d60892759c00300021ad435488110fce3acc60f4e9385ce37ae16c88069ad3000c000838f0f4e32343a3862d0fbe266c2c18013002215e42e782e70c0e183440d88058d6e2012646c20b044e0914769438f800600041c787f705ce095c7604805859e1a721c7c001000620143e88241071d2016173820b001e004412981fa871f000c000820b001e00441c7828303fa1f4414387e70b7e3bb21c7c38f0b6a3bb21c7c00300023bb42df87c70fcd0b9e402800300020e3c3ee8ef50c5e1f5c4bb82e704052cb629783f1082d1b5e797880685cf082c17382830002000c3cd881b0cae2c32173c00100061b5c401879b1e5e1f9c5968607000600041c787dd05ce3bd400980111aea19242bd85b516c92cb60018001071e1f741738809100a1b5c401879b1e5e1f9c4d587d9142e206c32b86490cca20d435a8d688f8f19245b2438f871e206a39ec0a71b890e3e749820b001e004436b880303f618ec31c800300020e3c15d879b0cae34f434f87c71d390e3e0018001071e20dc36b88030416003c00881fb0f9e09843d38e931dea0b9c40488050e7a204423b847b101a202c21782f48e7b000c00088050dae200c105800f00223bd43e780a719190e3e00180010dae200c105800f002207ec3e782610f4e3a4c31d8ef5100a004c55a8813014e3cc46f5881108ee11ec406880b156e0d0c102801d0e721cf439f89f10ece1c343c687af071e02fc6e284a9082204c45964deb900a3bd4749820b001e004436b880303f6000c00087cf014e18ec7988c8d991a))) (q (q (ReplayFast.packedGroup 6 0x5c400580370fce194c3f7875505de076402c826d08d2204409e82e704de20540b28c8d04160034008819103662c3417e446988d238f2009c7a30eaa000400181710016020c01b87e71dd61e4c019881304de205464687fb001e3b4c74d8f1d0f4e204423c813d1a0213ec4058ab71b5214a400e8ddf0ace12c43d886e50e1a379464a400f8fde1d54000800302e2002c01b87e705de0764173826f102a189402c8c8d0416004c007800d002209b40b2819103660bfc17c8131027a0aec408822508d21b0423186130c1e35342ca8679051f17942a940378066204c14380370fde2da201bc26f102a1bb46468003000228ec753865d0066204c00180011da61e9c63d8ab708f23afc01b40838002000c019881305ce016464687f704b2095c3ee87a70b5a18cc3ec8a4903ba3234001800100b20b9c3fb82590fba00cc40982570f4e16b431987d9149207840418c8d0006000402c82e70fee09643ee80331026095c3d385ad0c661f6452387fb0e620a3c019856710251cc664680030002016417382590fba00cc40982570f4e16b431987d9148e1bb42b341718066204c02c8c8d05ce000c000808702e21fdc12c82570fba1e9c379c5ad13fe18ca0b8c087191a27d4043842f02e2113221fc34313f236c20b8cc8d010e00cc409843f13fa1d4c38382ef00b207640b7826d000600041a187d303c21cc44ca8b1509521bcc23d863b102220d409e84ab0fce03043c986510cfa19e414185b505fe05c42b346f38066204c646843f04de2054177805903b205bc136800300020d0c3e98013001a0eac21488111cf23c743f3443f991a2004773800300020b9c02c825b0fba3234317426f80b23234019881305ce000c000843f04b6094c3ee87cf0fa22dc43ec8a491dc600cc409800300020b9c02c843f04b61f745b887d715061bcc408880d0f2609bc405881b86da205e21984fb08d52026009800f16d909be0008003101a1e4c02c82e7087e1f3c13788090de6204409e80331026096c3ee8b710fc21b543eb8a830026003421984fb166920360198813000600041738059087e096c3ee8b710fb2285c12987d104de3cec40446f38066204c001800105ce016421f825b0fba2dc43ec8a1704a61f441378809191a11a472984751d8111a60018001095213342708f0e887f09bc404805905ce000c00088170de609543e887cf087e002c21a879308d2204423b8e9b1ca61f9c254864b15be396c3f744698002000c40b843f001610d43c986f3085a004c00684fb08d211ac57e83670fa611e41d344698002000c40b843f001610d43c984fb00b21bcc3e7826f101204f430787a70066204c3c38789148e1e8c6a185290b6a12a42578e530fce18ec33c443f8006000417380590de61f3c12a87d1102e183c304842d0066204c3d385a304de20246468441010e10fc4fe8e0f0e0e1d943c387a10f6e20446f8813d0fa602ec649846909f2160440d85cf1d261a92379c6f31022000c00087dd102e3d3c1b3836d0fa63a2423a880d1c1e10fa379c817085a00cc409800300021e9c2d187dd16e21f7c4cd87d715060fe43f0870d0fb2291c1378809191a1bcc27d85030f2610d440687cf027a3d3c2348f428de7205c21680331026000c00087a70b461f745b887df13361f5c54183f904de11bc379800b086a1e4c4ae87fe936f104469a495d800600043ee88090ff62f2405284b1095a25fa379c003000200cc40987dd16e21f5c5418817085a2bf43e9846b06ce148c3f086d504de2024009800d08821f3c240813d0de60e8a40bc003000200cc40987a7136e25743ee8b710fbe1d9c3e78df10fa6110440b8481002600347a78367074d25764db842f102e204400180010f4e09bc4048059191a0b9c30f82550fa21f3c043813d13fa1c1c3c387a1155a1f4c4ae8c93097a1f9c40d8e930d4e3bb2649c013001a2cd6235852d06ce201a4aec00300020b9c02c87cf136e09543e88087191a205c408826f101204f43d389fd0e0e02ec01988130b461edc59c895c936f205c4088003000209bc4048013001e002c4db87cf08c632bc09e84a908f2202c1b68b350fce3bac3c9843309f62ec42354b358006000417380590f9e09543e88ec3103526de00080030016205c408826f0066204c3ee8b710fc21f8c36a86dd136e1e4c77587e7000600043ee880900b23234173820104161fec00780110f9e09b409e8ecf0a5e07f45e483f10506140c17d874b8e960b024dbc00300021f7440888090026003c27d87cf16da2f2240bc26f00b200cc409800300022cd43c9881700163a3c3ee8b710fb2285c13680030002082c009800f002207f423182830952138478f87e6902f00cc409800300021e9c2d1826f1012016464682e7192626dc3d887b3132a1e0439a87df0c66205c12a87d10f9e021c58a81db09523c02649c0331026168c02c8c8d05ce000c000871d0e421f7c319881704aa1f4477287ce936f000c000803310261e9c2d189b70fa6324c40b847b08523d02649c0331026000c00087a719260d142d187cf086632343fd8b710fb21f7c3eb89f113362a0c1fc8e3b1baa2e544af84b50da138ee0528e3a9bab02140bc80b91baa38ee2838dc4966b2cd44068e0f885e00cc409800300021e9c2d18059191a0b9c3e78edd04aa1f745b887d90fbe1f5c52389f10e42) (ReplayFast.packedGroup 6 0x18346894bbb8506343c4284b3f9c46105a598c6d107da1dc63b8841695c30124023804b097a12cc432850d10c12b665f487d8957301ac03485f90d1617fa2c4cab910d215642c4885900d601942ad804b06fe0e942b68ad88b132ae4434855910da3d6439d806b00d2019c024804700962d5443a864915b216d42c4886508ee1b1c2a9885d0bfa13e421785e115fa204c3c38861142e12cc33045898a4601ac0348589172217f22c4cab910d21564436836d15b215b42da8b5510ea19241c0855b18b23d6439d8049008e012c2e785e10bc62b8442a8b311bd225943f78b250b112cc6309847f012a118a56cc06b00d2012402585f90bfe1abc2f04ab995b22ae47ac4ad98ac23d640188b3108f221647a985a115b221b2598c56100d60194018836515b221b42d08bbb10b12b662b08f590c0e01a40328b3f0b1a162c56c8845166218ec0ca4b3f80d601a4017803117d62cfa5ddcbbb066a0e927b0c479013d3d7e1c782fa86cb0cbc1b24f5d96a219fa7adc49d10c13d665c88ef29eaf03642524f5582da06427a9c32f06c13d463d98735163e27a442a4b1f80d2019c58f4f4f88ee11ec42e8859085e0db47a748219e8a21b45aa886910422ae27a7c34308d6159452387869e9b0cbc4fa4f458ba62faa598c02f172e057c5984f4386863d062598c429e7f302c39c899295c301a40338ae11092097c1938d4785262142638c32505920ada570c86d183a213439d86130c1a0124023804b00622b84217843310ba21846a3885910820db469084f918e21272570cc1d109a181c3068ae10d3e210479284f90f0e2eaa03cc36d0db101de03c80770c313cee17882029e3f0a1c5904dd9886e376278ec33d0ae92a3619e8a8d0cc13c3e2da85f88b37181c2cd4f018c4a1862776c57f00d6019402585a51ce62162775cb710fb2291c2cf85689dcb10e421b8c589ce70ea473983aa9dc70b0c76e80f504ed3b7612881f89da7071c2fb4ecf8c3e3b0e12d863e97e30a7c5f84ec1844200d410f4ebf82062b04753c00901353a3e0fd81f702023a3a74dc1cd03ee3a4e14d829d007d3a3e0d1803e9d1307543f64e8584c2008a72ac29701a2041a729c47f00460e92728c43d08761fb271ec3e7020a00fa71dcdff0ca6139c51789b31c1f0a8433d4dff8ca619f433c82a3136537c621889589bab19f4340860f0c22118c2b981fc9ba31eb42b44dbd885211d42a645bd82c616521a0c5bd068136de6ff863e82831b246db8321028200fa6dbc6c91b4f071418f44139b4e1494294841301d225fa6d4c2d30d3d357e356864f0bbe0b4434e4d4f8d66351269ac84d000a001c3f64d198ab61fb2682c6c31997071c2ff4cc988521b342ab4cc18c4a164c1ba801a995f10d47428ad29927022463a8a711729323603c8d4c8f9f210400380050f9d31ee114820298eb04ec25f85289827185c304821d044204a40574b79875634141d34b4980e6027259ac10101312cc60348065032126e60248047009610b421a846b09f62182000c00113712c360008d18960300046094ad180023952512c00114492a1e0008a86945b000451642e580020b92561c0011ba12ade0008dbc955b00046af404f8002013a026c0010099005e000801680a3000402840198002006200dc001003520c6000883092eb00044ba481d80022072535c001199529860008a6a945f00046644a1d80023302500c00115a127fe0008ac293670004530498380022872155c00105552066000881892bb000450047f980021fe241ac0011305205600089b2807f000401f481380d6019c5bc4811820a03e413e48098002184430586170c2a006400d801518b220242da8811102a1f1441a8599106e257423c87dd0b3e2dc43ec8a471026118c1d28c6f0bde19f24aec8110c22257433e89ff0d761f724ffc0011012205400c801b0c1618542cc88370f8a1f4c2d085b513f32c045b8495d9022202440a8c5912b927d61f2836092bb185c2e28c6f06c2118a41ac0011012316453080011012185c408845b07ca20541b0845f0c22006c00a81010cfa0ea42f78808902b16fc4044813867a1592408c0011012184462c86710cee2b42406c0011a9d20264048b1b0fa9202e07b80da901320240008c5919960a843cd480996a61f52401c62f100310cc57b46ed8c9e1bb23ffc2a9061203fc07d867d0ff718440fc475381f60c8a398c64d0e3f16b44ac46ed8ca60bb236bc0ff029511a61178b30887f07e40fe826102b50fd63558b4885fb0a1c33542e78292154a137c47107ea11ba105c0a508de044405d417184ae0b0c6864083859e095c10d40599512113201bc42f0067021c21f401188f63bba007c6cb1ca1000600087fe801b36dc4fe4001801a200c36b800080071aa434e4001801e00344018001000601641738c8d04aa1f74019881304a63adc3d3400f8002000c37687e6801b00040018171001609bc40a8c8d010600dc3f3800d0e3e28ec75380010006002c00180011da61e9c78e847910162adc63a400d8002000c0b8800b010600dc3f38eeb0f261e8c00885b5001a3a6c35d8811027a13ec29484a9145e2022006c0030002003c141800d0f35004e09180ae80231e8c000800302e2002c04180370fce3bac3c9805900260a0c3cd8653001a3a6c40884fb027a14a42548e530c7619f2006c0010006)) (q (ReplayFast.packedGroup 6 0x279643c8c5b10e22f4c5e78bff02ca21142d689e510f201ac03485670b6a174c2fc4bd398b621c443c884d17a6029c67a887917a618ba60ec2cf15912ffe113824f049a091c422885510920b3c0e58cd697a708cc11b823b10aa21146a78870979f0e8c43c8bbf8c42174c2ca4a45840e29140bc4b4d80120262587c3d3079a14ba583c70701812c1611f8e7895ff10d44304af3897a2b7a570c24b1cad29064c2861889eb1f645238d5281d703ac17d405b98fe13d403580670aa6016c286887880b7016c42e8e27008e01240258861086601ac03384f50aa6148423b887108ea216427c8069148218ac3eb8a8315fa2c1227ac05b10ba133427a4a4180d601a4583477b8ef61e1a409c42f18c1131e14484c70cc91316262833f08911f2e0b5821a8df71f641f9c5b715fd0ece4f887c1089216cc1f983b28b13188c167869e80b721e437d884100b61624438869715e618ba2c4c8790df6389c21788410b1221d403580670092011c025873b0c3611ec2a9881310b213e457088610c961f2c3c38bab08de21340508a410fde1df458a8c511091290660e885515be212442882d914511f2e325842f074627c450b84490cc20cf41a185b50aea21a202dc6fb00d6019c3e584f90aa61cec37d88790f9613e403580670aa613d432a8b4d109a10bc42087d71506121c4bb852310e208ec02d47cb8fae2a0c3ec88790df610bc420806b00ce2eac42686231482154c27a86550f9529063c88a1710f2162443a8049008e012c2868ae110c2192c7228f2101860a0c52046fb98da210437d824d161d2c0e73386e495b7095c66b46fb885e18bc3ec86fb1815280e21e80d90cb2128237dc5891829016e02d80a71756264c13781190a131bec28447db94ba3c6a3abc3a3094218640e68c5c80f701ec62c472d839a07f22c4c6c10fb621c45e98bbf00d6019c2c485531406012c02385210ca219f43ab87db10e221a439685b51c4e2b6c42e847510b216ac5814adb8fb621c43178a0300d6019c2c485530096011c29086510cfa0a0c3ec8a4915b621025dfc5bf0e592cae0ee8de894071cb450185bf10d1280e3ed887114061cb42da884109222c0a3edc72d0b6a01ac03385890aa613e4713847b10b221e47a2886d16aa21a42d08f4e8e5b1cb42c483f48e5b162439686510cf11cb62c4806b00ce154c023804b0a41162626884f488fb25dc4c943a38e5a217423e8869177e21641a1858910e200c41b28b2b17fe0e8c43a87ab0fb618cc3ec8a470aca271e2da8b1b10f11f6e2c488710fb6162443883a310ea271c426822700d2019c3618bce977f2cac018847d0e5a0d945df4b2b98ee2cac436847d10d200c4396836510ba162443883a310ea01ac03480650a3a21641d2858b0d8217f228ec5ab0a3931de39685890901147628e862a98af07ec0368a1c965711f4434858910e2167c396885d0c561f645238b2b009615fc19a847d0e5a00c41b2806b00ca0e925e3ce4d0cf12eee3618a5e866b0cd41bf49f98b3e27e25dcc6ab0cf91cb623e872d067a16244388869074621d45778d4110f12bbe56c862a8e5b0e8c43a847d0f5621a430984630e5a116a572c4d709e928c6035806506b60e9223ec559074621d403580690092012c2df8c570bf10e8e518855b18b20e8c23e84f50062012c5724a31874628c4436858910e212a455c8868946315fc2ac8a3095cb203c4284ab996e22a5e64b87d8951f036413f43a395de1624438865d0c2600c41d1885d08b62a3c4348f53152e167c4368d0f17752a5e2c48871152e184c57783a310ba116c5e38a8f8c26116c2c488710ab221b4634862b0fbe266c68943a3874602045778ab90b1221c4309860d0092011c0258031151e15642ad886d077a12744308eed15ca3c6a547cab900ce01ac577854f10ca12f422083a301021624438803110d20d945ff8a8f08962b964f88ae4951f16244388ab900ce01ac577854f10ca12f4018844106ca21a45ff8a8f0fde180463b43a38b1221c430a88410746089c123824d109221546a381f88747210455c806700d62bbc2a788650c26117c42e84bd0b1221c43068049008e012c018842f0c5e1f644f8844907462ee47ac83bd1eb52ee6577885d067a01ac032886906862ee21d1c33d00d601942ad833510d20e8c1a1885895df2bbc4204f63963a3c6a577caef0b1221c403480651ec6089c123824f10923d9e4228f6582aa065a7b1c0470092012c3068613157200c4577855b077a127443084330b1221c4793862e9a271624438855910da0d6c42c85a506da16042e78d129eb310c425986490b1221c42ac886d0c2a01ac034862f13961f643ef8081010e285c4cd88491e42198414185b503fa05542fc88450b9e169c2c14aef8cba2bbc434858910e22d062db8b8695df21a42c4887100d601a4032802f006216ac2cf85ad10b221b44228b411a1e2bbc2fc858d0b1606540c883a502be0d9412e84750d9d388e30a860704ae087a689c06b00d200c47a9856d0bf12ae655c887897771624438806b00d201942cf85f90752162c4364ab98cba00bc0188ab91a1e21b45dd88590b9a01ac032855b0ada356c1d24d0f805e00c42ac85cc97772eec03580690bfa173c2c486a310e12eee55c85b50b1221c43478b4110da169431587d9142e19245dd866298f331e43304beb8c2a) (ReplayFast.packedGroup 6 0x21e442080a71e6a21844c28b508cd7161c02d886510aa019c410807b10ba12f41d18049008e012c3308d0b0cd6214443c86010c8e218443688710c362902436c28300b6219425e849110d20e8c31789cb0fbe1f5c040872112ee07f40aa8845130a18642c0862310da21342d38f3b02e9161e033822710aa1244434806900ca161c438824b1ecd161e42a8689108a092442040678092011c0258de90b0e019c42a89b9847e2102033c9b9044e197443c86b300cd26e60258049008e37a443882471081161e4dc887110a2271c0258049008e37a403d885d00b6219425e865d0f061df439a87ef05fa215443c85870d66211458f82831c0621024e3c04b0092011c6f4807b10ba016c43284bd162d26e603d885d00b6219425e89b8904301ec42e805b10ca12f40248047009620844388b4f1bd221440e8884d045e26e6616862e929b021c11681de90432d3c4a6805b10ca01ec42e84bd092221a41d18049008e012c6f48be51082021c2bc833d1b6a210403d885d0096012402388211bd1253603d885d00b6219425e8049008e012c3448de90c9219843f7872f10822086594822d17c1161e34486b304c6019a03dc879092221a42c388710e7601ec772846306aa0e8c30d88211372186203dc58710e201ec34483a3005a026443c843900e2186c30c88218cae2142344c49110d201a4032894c8b0f016c4328049008e00b402585871bd2210458882470fb2285c5248d0b10c21a2404c8ded00e2208433189650506214442a865904f60b2443c4821805a02640388647138e21e2344c0470092012c02d88651082161c6f48b110fb2285c6858861086a124443486890c52118c595845e8b0f1244434807b02aa0e8c2bc849110d2016c432807b02aa208440f8a310b0e21b463489e5108218ac3ec8a17171a02043f0870d0fae2a0c1ad88591392198c14181f7044e094c12e884d10aa2e9e09e8c3693930e8c3008647139221e43118c4910992e3622f81fd09520a0c3354a3180b61244434862914622cae1ad848494631244434807b02aa0e8c2bc4821892221a41aa807b07462554248886906aa10dc410846300122caa410c49110d20d5403d83a30af2210463286898d121fbc51d8b108d1312a432e82fd0cd621e442a885105061a2458f458780f61244434805b0b0e28c40048355086e1ed44108b2b167712142304b2b805a026257fc48508b528c643c86210b0e0e8c025837b153d26e642881d518b125360aa8b3a90431244434873b1042118c1aa8c5890431244434802d1042115c3da80989043187401689ef0131161e2488869074628c41ba8c59087221440ea88790b03188432b861880f71244434805b10ca0e8c0248047009600c44228581104221b42c388710b6221641ad8a3106ce0dd442083bd0c9239f43ec87d7142e2a0c33089b9095212bc2318861129a12742528d5500f6188430c494d80b6011c017804b0062195432c851f129a127a2c3c8450b0220842c348498c6a35ba410c49110d2169c2d4887113b221622c0c58110e2208443688451092213411c862d0fae25dc3ef899b0fb220bc79249e58092011c025843513ca192c430484993be19244f2884893bf188c43c4849874619245ea86190c56016c4328049008e012c3ec8a170cc212bc428865910c120862c08871092221a41d188210c92279442489df03962ba61aa8da093cb2bfc57448498c4a0e8c30c8851105b195c43c482190f2174c02488790c420e8c4104635905a2eaa2c0c845193616042c3cc5b10d91606248886913b221641b6857f108201ac03486350b0221543648e590c7e17f442682270b9e029c2c387bd9d461efa2c0c49110d2276442c836d1082007402d886500d601a409e824910f21abc31f85fd0b9e160432487b70f7a285c38689650e8a2ebc424463580d601a4024804b0c3618d45bf4745814e02fa248c49110811c0614f867e85231d14148408d8e020232410c1690b291ca639488508f570fcc720406780d2019c017802d18e20c9a248cb8d092221d42db805b10ca27944368821132a1f7c5b888710fe221e4024804700961eac1418b2b0cc212bc57f886116a237a41438bd310a92d4632a861b07462e9a595c49118291eae24888750b6e21e44f2886d104226543ef8b7110e2186c3f883a30092011c025866b0cc62bfc32388510c3207340e88de9109a08b40258049008e37a43d588791042124443a8b8d1ea11eae4108995092221d43f88f2a89232e3441089950fbe279443687ab10e2167c248862c8f5721e432785610f562e3441087b30e6a0124023804b0cfa0a0c5e78b2b10f22e3432785610f562d425c6c821132a1f7c4f2886d10f22dc4357887095ff016c4328049008e012c25e84af15fe2172410c9e510da21e44108875171a1abc4388bc78b3e2d02394c293163d06d617f86d10e5206d255cc2c90d39271e428804b0092011c6f480811bda077c141828704f60b2442a482193ca21b441089c710b2168443c86a90c9e15843d58bc6938f21e4354864f0ac21eac33c85b510da321c23c88710b3e159a410c56115721eac42e8ab913ca21b441088710b3e271c2b3482190f2208464c4ab990f221d455c86af17192ae642e805b10ca12f44f2886d157221c25e9cb1f10a12d465a8867c979f1a9c30d82270c7d297e32786ad14bd))))) (q (q (q (ReplayFast.packedGroup 6 0x41415a4c49834606840ff4b3f8a4a381c59f4c41897a3022147c5e3051d30b601680070f4d21060168625044216644208594939303e44e440b580da02d260ac6571e2d2ffe0968d388e8708ac2d185690f521ecc4dd89770e4a1cd42c185850406081c0ba81dd03c20fdc08a82f101da32543a14bf18c1618542cc8cf7035a05a2271c02d09be138c01f4be589aa12925f0c94b0c9624b2381c02d000a001c3cd46fd846a080a055c0ab01161bf43814bdf805a16fc66d8a8697ab00b41ad8ddb0aea15e441e83e7034200fa5e9c5a90b092f3e1318eee8e331854309812b0e312ebe30e8594974b07543e84b9b801202ba5c8c5df0d49272609189c8932312841ec8990971b034413f4b8b8b3e23025c2c23b11612e061e880ed16fb1ba43af834696d710cc5b1c7d916b31934605497b92f626aa5aac0d900a12d463248c6a969f0b4c1688de895132a243184b458b6a10442fa4b2f9ce600b40c58022959305845644b2b82ce165258bcc090fde1eb457d4af1897a277a55bc0a71c512a06016842908f63bbc2a6826300460eac1d48329157d297e1a18a8094a310bc56b4a4f88f60e82520c4bd085e284632489de93cb19242db89df906619824edc4a7093a03e406d49d9807213da4e4c07501b526e6016800515a121e669689170966248a43ac3d9077921c61f184f690d304f45ef8b1290cb058410e485d810e08fc7a448598452029c043813d13262d6405d485585ba23ba428ca11132521360168007000a1f9a422cf0d15bd2106094898c906306b4416c02d156d207e1258a4e8b3708b44c94597805a03d401f44f18b36165a276c4ed007613c217ac23105e9204e1168b9a827f017c09f46898b82393a2dec5d70b79190632b8cb48c6f194c5f845878c3619022b6c61b0c6d12462b68f4c87470e9c1fe83aa80b700b40028007106d012e0168005000e1fda024caa10091004e03a8012809300b400280071061011e0168a50805f12f431987d913e2285c02d402d8d12012c0248047005a37a44dc849110d200bc43a83a316aa21c21d1ca41103e00bc43a849110d20e8c2c38575067a18bc3ec89f114922dac40984a90f5d207e24889e510d1204e0258049008e00b46f4849110d215cc57840698e1e1e0a02dc6650c021122017c02f0b6a01a442e88410d12012c0248047005a37a402d8b0510c91d5e14c8efe8e7712f46d946899392215203dc33d0af901ae0b6819480d3204c42c849110d20e8c533406586b6118a016c02d00d621c4032884500f6092c42a4065805a089c248886900d201947b2406b8e761a2442a8c5310ea2c5c3bc8a830eae01aa344c689108a00b45978231109901ae2488869102621644ec885d085e1a24024806b1b8a0284416406b805a089c34488450c3a18fc420824910a22152016c06b10aa00b412f881f0c3a18fc428c6b310f1207e248886910262164016806b10aa314c43a8b170ef22a0c4ec885d103e3714050842f0d120124416c16b10822eac5c0481f805a1cec3abcb7d0ead00c612882cf043900b643c8871092221a41d1882d00d621540168a5f10a100b62488869102621641ad833d00b600b401889db09ed01ae0358871103e21465958874903f207c302860b00d621c44ef885d085e18bc3ec89f110a20cf43d7844d095202045b1849110d215cc7ae481f903e29064ef885c903f124443483a3105a016c432806b10e218bc3ec89f1168a21d42488869102621641d18049008e012c19e834f0f5e207c2558a40968b01ac4388b2b8c5e1f644f88b17805e16d44098859092221a41d1857516560d6c42e406b80d6213424888691026216439d89d910ba10bc5be8841162e21d43ab8ba516552c5e2488b5510d101ae03589df892221a4409885906b62142035c06b10ea217459788710c5e1f644f88b2a80d7277c59781cb10e2217402d88650c5e1f8436a881310b201ac0328841090204f41d58b17067a276a597c1cb092221a4409885900b6219439d89d90c3e2174420813d162e1e8c3be8b2b16aa21d2595c49110d2016c43283a3005e12f42da8b1f9e3a1eba58bc05b10ca0e8c024804700961d5c29484bd095621d4520c8610ca229023abc75710f1204e2c3881310e22e445974ae58452077255dc1690b3125ae040844e9027204c314805b1392161c035806912d61b3c2ff496b8b0e01ac034896b0c561f7c4cd8b8b0bf125ae2c3806b00d2169455d85f89027161c428833d092221a45aa887110f22c6c4b584a915ca204c42e4af1970a0772518c137168927961d185870aed27264e4858710ea01ac03486c30bfd276e2548ae50c5e21743ec89f10f5d272601788790d6e2bc24e3cca3093926161208287199921b600e824902f921462488869074620b62c385748eaf016c4328049008e012c27c84fb10c219544c287569043188c0e882d904391ca60bc872113ad1c560ac857a8b0f124443485b50b7e161a335c1cb18ae3b022c3c02f10e9019e32789da805f00bc033807b90f21adc394402f8b0e19ac3f78a3b188219ac3f986d50fd21d643f7877d00b6219442a806703b2208403d885d097a19741d18049008e00bc016804b16fa21444268255085e112c04081f9056a20b430c898510c2192c27d8c750a52391409e813701161c54062485180ce016c432866b0fde1e2402480470096) (q (ReplayFast.packedGroup 6 0x416e0b3822495a30014568882d0449416657d88e8a0af38541b083e3093941563ec9053942e41344775051837e17ea810c5150a2e4082827c00501b5413660488e8a097097c0fc50498a16103a823c1d1208b187c30c504383a209fa820c8d5045e22fa780c1d11e014076096901ca07f1f1457787dca07b231446d859b1125323e3248c8ea033073480c503b906a0a84561503998a609fa689c2391a2540de3118bec85571afc1555035926e2484463890310d22252819c4d3007d40c6217891ea05f040c08281fca0470154811502d84a64002815c0a7110140a60d7869a86130c2418585549fb7072c7ed50279afe2c2447f50259e5607e27c3c1af1f0d408e02b82eca043213463484f5800e001427a501f83a6014280ec055024a328c253501b81f2049406d501998a607f280bc2350c59405646a823b1119404e32c899720061272202c005080a3d5e32c843d1ead40463028fbea01f3cac5f9c1cf17e540361eb832b06bd38fe71f803ea017024403f50099fb2237c46488e111d6226c17a8880a00f3f645d58880a00b015c171500399460cac0285001839607ea7ffc8dd045e231a7fec6c91b1d3fee194837a9ff301d40574953802e3b0227ac7c509ea18aa4a7c94f11b208a447f494f929e254a7fbc515093a3fd621d843d00a13d261b68f489fc701bc7f14ff38c9223ba7f8c43b087a013a7f7c05300ae147a7f6c8e311be23bc47388b3160a220215ac03b007a0ad27f5c8fb050e22fa7f4cca3093d3f9e732862c9fcb19244a54ae1915e2b844814ec591da238c7628880894704b4092849f893e183c2514fad91de226c7d688e89fc703d406d4fe1880e17ea7efc9451fbb296c489405980b218aa7edcf2b04a207da7ecc42f11c53f3e7e789189faf195428a84a29fab35fc3194fd384c207da3a1c93d10e6250c45688db0e8623127e8c9371e5e24827e7c4bd125d294e3108a529f9b0e6c7e5c3dd06bd3f26068810104fd3f1e6298b8c953f06ac17549d58c0a183454f438786da10bc1c389d50f9938b60ea8280932f10f44cb48198d8a38b440c4fc5848e16943184135826a14a408b80be9f870b2c1924fc182960c8a4d4c2af13513cb60e68f2c8c6b1e1c39c86349f7f10d46578fbd994612925bbc46301022dda1a5c34b074a0f5419d4fbb88ea3e9a7dcc619039e006a7dbc61503f53ed62ac85928e9b05440ff42c18e9a0b027d9c5590b293ec60d581689f5f193c3548ea29f5b09147d5c5ad0f553ea62ac80489013074c4044fa78ab22f527d2c127182d3e8e00c82249f430b6416f8f9f85c21c0a085c10b1f3b1b9438880c480cf019c33e82ad1449000e32785db00053e6e0b082249f330b7c17080069f2f118441e809892cf0dd44b34f9584820a1c6018b689f2716ac3194cf58bba33d27c8c28705f53e3e16a88f092af15644ab4f899f1224827c6c2c304f52b6e4208ada9f1735544784f89895636ca7c3c1a70bf53e16096840d035e374e00280070fa904e609c8dd29f070b3402381cb04a20b2c4dc82209f0317542eb89b89eff17f42fa819d039105ee390817a9efb174c35b86a09ef7072c1298cd69ef3072c1298f3a9eef17644184f75854e052a7b9c1cb04a621927b8c03f06ba116a7b7c90b16d224427b6c55d002d3dae50e809b0072056a7b4ca171a153d9e38787f49ecb16540b380489ebb059c16f8b910c1a16527adc3fd06f53d660b382df04393d4616c86570d493d3e0de85f89e9b073c3ea4f49885e1b62336c66d0d7e3d2419180ff04fa09e4677811b03aa134406e4f4987ce19b40ce8811007d3d16320869d0bb226e279dc1650c4a0882795c2a7054a00fa78ec24d027a28e2786c25b00452ee6270864f17713bfe23c825b0c853bb612981cb1c0539967328883046a21fa732c24d0476232a2abc5571cca1532772c64d11c9304e00c8c129d4728047498ea29dbf11e464c4ea38cf619e42748b009d3719f433c8e938b8a2c02747c4e107e93a162ef869c9cf309fc09280dc9ccf0a5c14a803e9ca70a8c150803e9c9f19f433c82a314490ebe1d7897e9c9b38f45008e41854229aa71ec6a91a8d38ee16c86a51a9a08926aac6c11aa9278e243883913c505060a088a70b4e24e20a0c59f0b5a22a2016c02d0281389e0168e3c9c0f00b47424e03805a3a3a6ffc02d1d3536d60168e529aab00b471d4d47805a37fa000c02d00012c360168b0c960300b45804ad1805a2b42512c02d14492a1e0168a86945b00b451642e5805a0b92561c02d15852ab60168aac800b00b40024007805a001a40ec02d103929ae0168a6a94c300b45304ccf805a333a517c02d145d31be0168c6e940300b450049ff805a27fa4d9c02d1365260e0168982855700b41554819805a20624aec02d12b91fe601687f8906b00b441a476d805a1db24d7c02d135d20560168814804700b40114025805a00924c6c02d131900fe016803e9a8310bc69ccaf70c5d344e2d38ede9a1f175467ac37709e132d6016882d000a001c00d84f09957174c3108bbf0b260ddc0234c9b8b3e159264bc02d09b2135401f4c878c9e19444964c7f833e057a63bc55b0fb931c60d081fc98db00b400387dc98d300b428a85171955319634e88310449317630983e507ce118a62dc02d02aa29fc2bc83e51d1d3166303860917a9314e0168e9298a3) (ReplayFast.packedGroup 6 0x474635c8588a39f13348da4da98d7236a28e6cfd915e94636311918d0d3d472e3ec8a17230d409612e9024a3930b44169884ca38f176c16886a0a07719542df903aa38b265c02851c38caa0b74880804ca0771aa481d51c18b8629840689120a37f12842a991bd823603cc82751bb82ae325c57f51b9876e00fa8dbc3d9094d46d65698ee9024a3f8a8d9cad31fc63ba28d8c8350b8e383a8d7c7fd11852bc62178af0a35b195431182e105be445c63651ab85a61c0a632c1d118c920163118804a353176c381515b91aa24f487fc23521fd21ae435915b10ad3d162178f2498cb0b643118f4518c9469e00387c4a34b38f441a85c705422d4a8d1c6230c81465e8cb890a9ea3188c7a851a18a0225fa8cfc8fb125e23545d3888ca33b240449a88db174e224a52dca5b1221466e604864911f62b7c45f5199934a188c8c851979272431c48c519591d623847ec8afca327173c2ed805b000a001c53e87d2a323015402b85d905c61a825bdd04f000e2dea8c7c2df0d3946362ed82e11099462e8c4862aa0b341643ec51898fb2285c4779187a0fa41328c2c1470aa5460e21a865509423f8c23151819286431c48f4631807218c28bfc60b03f145f629488e6a2f70b4c28b86a0a2f30b748bbc007000a002a8bad05f1dd145ce1418680a2e322cc1238880a2df23f412088c0a2db0edc1dc837e982710ec21e8c12a2d708bc102516981f603f40fc4423899e108c2a65167853223c224dc49b050136fe0968dbea297452c13d516587e61eda69bc2951cce40cc69b516393ee350a8b0c65109ae280433c89b318de03dc7df8ee89cc3001c730515f9cce0b14191400d948e0032542ca850fb1063612e815103194576031805f0a5d456e031805d06da0e328acc1c704ba1b34795831ea2af0a6c0a881cd03ed455602883bca2a71b3453b51518d9a051453b514f801612f43f24fc7839a3f1c01f514d9e2a31b25c7c02b0da21ddc4af8417171d452e16282c718d930b60028c2ca2932c0433f4b0f8fc21b543ec8a47027a2c3c29783c9193533ee67d8552a28f0f4c2b240eb8fc61b743ec8a17051203ac332514585321a028a1cd1b0cfd45063608680a27f046c89ec0f3029144ee2668dbca0b3291c82c51058f82285c6049105131d3cde46088fd1e6e24e289ccf83043d44de1dc804e9ddb3bb415a9094a26b092c126887aa2670254774513180aa143c19b512fa242325c709512d916e08bc466512b917208bc4674631886a025c884438b8da61ddc1c54419848a093c43e4111849e007405286310fae1f84541870d08e6044405f438b87160e341e48418a253226c11c88c8a24f399c7c65125852a09e2891c1cd04fd3e360e88f8ca243325c569511ba236244288fc3bd1ead447668a8adea237241425e8908a1ff19246a04ff7a1fe3fda88cc4970501445e28a89a2a22b10bc17a511386da24422fdc5d90bf544462c1805aa07740ec33c510f854220d2547c1d5151d443638081571069442e4cb87d4a213325c2314997839a265a883c43b0942127406883b9007d441625483ad0939258e4b1805098db001463651038c2e0a02744c1d11d1140ce2679032a1a70b1486950fb839a10d44cbc0d921f6265a880c1d514d906de64a8727036d43fe1dd8050a1fb0eec00349d9807a276287dc4a707b240e287ccdbb04f143de3738964a1eb067c15c47dd8fda20dc3ee8d130f4d43ce2ad8016a1e310ec00380d7094d43be577892ea1db176c35050eb91fe0a1c46150e989a615142a18e479c8e00fa85dd09d2175439e62981cd214d43962a48322a093108482450e39cce09e2870ce6704f929c653887aea1bf20d424b8495054209f286eca172099435e86b88c4a1331b1c84c50db8a16143c00350d9839a186286bc911123e22b449e80371125435646984bd119d434e0df8322a1a3184412981f8a19f071c12b831ca19b16dc4744ac98c0a18445644e858c423a12688cd11119d1676312859ca197297479750c982c206c2863c42f15f943161ff840d0bf5430e30d869ea183186c3578640a0a3176c35b9050a17f196424e84a107ae42f6068803e948b08ac00e80a7148942ee4a288af1226237448182f5112933e63668cf8a17316dc47d50b786ba406285ac1cd215d42ce304849ca163035c287849ea15f314c13c50ad82ce0872855d07d0cc142a621a905f1f7e328c02a8fe2a13f427c057495b92b6159283ad0751285429e04d81fc9d03186c32a86b11d0142964598adf11bd428e84688b2901318944048618a14320b44dc821aa11f10f4847507d91de41f4473509f8256048c24f509d885e248284cc50f2132127a84dc53f0645426608d8552a12f231c1208902a12b072c12981f6a127195425084a50a2a328a848cbab111d423e30b86091f45423614388dea1171ad483c50898fbe421e4cd8bd2a10b0db45e95083919a2bf446b475382021d4a840cd8910c541fe0679002a0fb12f4471507b99de0c8a83ccca320d614543504ec59d8a22ca4cfc99f0c59401e80388c8a0ef09ac4145075897a24c27fcc22f048e21fa568cad102c23fe4112507380ea005a838c6a520d61272837c15103ed41b60368016a0d7101c6515069828a3322833c26d0439417e24e905f094941964a18afd1221418e02680daa0c3005c10f505f824e3f8a82ec15b0cd5))) (q (ReplayFast.packedGroup 6 0x1aa44d488351d273a4c58d525ba4ee496c478527d9df22202233c4670b09496e92d82f4a4ef0bd493b88b324fa23c493dc6550a2a145c93d8702a4fb232447388df1fb20bd427c91ff20fa2f0c4404f7385be3dca93dc61b05be494a93cc16b02aa315a93bc85911d949d61318644a4e711ec933527188f61b1c32284290bfe15dc0cc924f8312056242cd24f10b249be28688f0a4cf499c31e526d8c7a191430f82649ce311ec738526b88f610a45e79269804639ca63fc26318fe2f3a933c56d0c8949964818e3311292a5636384291529498e0de85f6a4c31b2413181c719e2147c0968d22a4bf17f465bccb70bed49760258e610f9e2c144264859a49e216492d88f0963b2c74589525b8caa145428b92550e05496658a8894a4af22545d588dca4ab186c16892538d5e49462ed869ca447001400387d29f9b08fc43f4859a49e488c47188e711be23c4477861b0a2a145c381800305760b7c42c4ef38d763f34779922aa44719747ec88df20fa1974911524f85ea23b2926c19f0af946b632a8623235a1a7a532c42514c9492e04484bf089549262d28a7c9c77195c71d4eb7847a3ada923c12d1f4919b63368d26a20f196488352458cb244027aec5df1eb91ffe14e87fe958f1b044d48a2f1d3520663628819158e25725c7cd89171d46ee1168b28967f362459f44139b12104a522c5a1148931fe3668c7ea1d310d48dd4e3b8c4638ea088c5b10221418612890609a6f1b3469b41b780c206da33bc4cf21d119b633b866c992712fc6494c658cae31928f1d1e3240946663549198a233125488c49639fea258a878c65921e142d601e90b4a1531164854508f8876423a7aec6251eb91dfe255877e9e2309047884da98a2636a20c6c1c1031942b631290ac9f8f19647e351178caa445a7fbc6551fed10162028a029eb3188c7ac4ee38b3e18b260ec62318392f9621a8be4972318845c84a4f8852293a3ffc1cb1dc50c4618887fe961b194c58651cd85de47328e3c6b7238d475e28691d6a3d319448f44ac985962b22547c659151d0aae32882aa929f07644a7524388120dea4abc62512ad3bfe30f8efe8e03194c3804ebf88b23afa6afc6211abd1a262ac86889f0b1a647c24ba5839a2e92713c1a31c4d490604484bf172948fe02f806105fd48f6281923b826e14a2791c59f1b063c8a91cc6a90c46466463189ad0bb63e7a91bc2e116f548d62df8678a467350447f40178032005c11052318ce634ec580522f8672157a848d09111ad3f3635d8651158616fc91586790ab620d40cf819b0afa3f342ff51dd8bfe337c21542f591e20bd43dc86a70ca2430c0d7861b222e1fe47cf82e323ba047c268828f1635477617a87f923fe1a9c32890c305764772915c65123d216fc54351dd91c6239c46f88b310b3220442c88c8a0130f6c2ba4f3d82aa4252798c61b1e612146043822d10a10bd617a88f10d92186c32a90c3238e445c8d542f5a3ba0bd479e922b0d8e2a0462a8025201248b60aa8261032e064c0de816ca457186c32a8e810d621a6c62a81af23520b8a89ec553227a127a79ed1dd1e7a0bd28fbc5a923ed3cf679e88f0a453181430486070942129c819900d244f170c2ba51cda43608cc43e4f3d8d8e186c32a8e8112e2445c2ed8f9f05c604948e68f3ca44b11fc64c52239fe648864198adea3bb4774478521fa00a1a928eec65505ea25c435785db0bb2430c15d88e311ce237c381888105c246a44648859116546a632a86af2186186c31f89710bb246a48e6c43d087601328d4c125203a128425383d9077a156c30c81e70af13cf625084a707b20ef490391dc95031b1c23d8b2f0c890bd68e686c71e7a238c17a8a8104be098c4748fd91166226c440803311c10bd68e68f3d11c61b1c17a861f04aa096c4748fd91166226c4408033179a238217ad1cd1e7a238c4748fd91192237c47586c711020bd4470847b08522cbc2aa861b0caa3a044b89117023e46a217ac34306da0bd45a1889b0f0e09844f88a2b11652cbe36384290aaa153407f814900aa014c5978b7e9e7b473447588e91fb21b1c322847b11c2220490f8f3d1191487e2d0921d86da2ada63fc1c7032e31fc0af8327034234aa608c1c7032a05b40d681ab0bfa152c1924b45885e30445a2521b845208b44415219814e30a290bcb05117d47364778ff3230e47343f44b45885e1bdc4ca83430b4229f41c385650b9e2d1290ac06f01ea026a909c833214948465828894a41f2c14459520d87ce0f7c2ff520b86fe0e92904c5a9114d481e004843d1d3a129a902c651158647a458049538876254a901c3310035480658e8448a3ff194435d89a9106a3a6a749ce930cf947f60268051009e2dea8fdc435099a11dc22d51f983963b028fbcc1114f947d68368828a3e70d0c48951f18332066c0fe51a7800a469a522c8a1119e22e4522888694d30d0c0fc808114d141860e58f8320c147be2db91ed8686256c6204b25964a29f44704a8995122e528f5c43509ae0b928f4c5c909b619e28e7c655239e1a824e4c49d1392129a8f3c0a7046e081a8f2c2d105a631b28f1c8350ce247860ab857aa3bf055481651dd8ab632028edc8e711be23245d38880a00b015480251d980aa00241dd80db094d475e26886ab1d920b928eac8cf11622c4c43f5147879e451a8e9c1512129) (q (ReplayFast.packedGroup 6 0x4b2e197835ea52b4b0494a82d51ba54a5630f8659248a3e8c057908e9c6b1b2c71a82c304b214ec1929295034a4282964c1d10c3e096c5ce8047043d4b1e0128196a58b489c2ba83db007d3bde00e8ef6a1cf055c87350b1928a244c52f893e9f470744823855b21e63e8a1eac0d70cb20f5485841e38452078a961c15703f9402606b865921621284898900d0c2640221eac54f07aa44c2960c0d70cb24afe16b8c16a21f196435e84d11712443c3ab82a31ca60f841e285532162052295ec2c90d3d2f6e414861917b63daa94bc1bf05964a5a04fc65903aa036403f827f0202027a6a8c8af11ba24fc6a8822b001a1eda95dc86712fd273e13189ce87b3196402a805301ae013487883d921c119b635f866ca57306f40b08194a2fb12f4440813d22f94ade0e68659171a429a50ac28314294ad62ff85f503520722959c6bb221e351c958c4dd13654abe4798883113a23ec01b88b48e87247c49e891106861d0a90bd21711194ab62db88bea5571aec76752a991b62b7c45849c5938a011c51452a78206027a43ac4a710ea1282432c1d105aa2192952c2290462225a951c4dd106a2894950c1530aed4a6e0d182b8a52f0c9418f80fd02954a4e0e6829304be3bca7e9c6090c7d01ee7e9807b04be18a492d81cd052607e432c91e9a42a09fa534c5a114d13f4e03d87f90d9218a492d865923d201ec3fc89211fa624da947c2c90d6619b63368756a3d3186c164928d24aa4a7488b869f252213e44f2884d1cc21f3c25e8e8c9fa7252c7f288c7097a10bc57a877924b1290625380d109ed082e0aa8fd280f718a492d928f041647fc03d862924b647a430d90c10d5e445c948884d234e39842db8a40a523196494d52118c361abc5cb51e9841647fc03d89371c223f94578894a9c2324fc2db894a92a7004c140467185ae02b4514456f92060ece09e889480f718a492d820b0cb2121c33889530c364a3486086af10ba489488b8c55172e2c241c0929f1ab6156c2b791c3000a156c21786af0ac234643f387e5014e4814324914f09f225c486185cf0576082439c89f107663cbc2da807a8adf055c2b781c91f8e10942ff4d5ba21a3f1c5bec5c119b5254e314925b0416254c6ad8e110c2647a45be5205885e12f45e151e9839a19644cb80d91aba448c0f8807e9c2344347088fc6a21b00e46dac1571029356e105862924b619648868e110c0e184c2ad864308fe33641ac842502aa36d46ad8997003538462e08e110ae944360e68c531de707e4744d215224538461eb835307c63d5c3ea49538c52496c0e6865904aa187c32189530c26156c23f8cd902aa15c40118ec1002643cc891899718a6356c6ffc425074933666ff85c11a75254e30f8255039a19645b090471be6254a5b0c26118b519c60e68659240a0a7c5b0867109ba443454790a696c31c042e485cb1f8d27964168007137234d47448b60841718a492d820b1206217630d865921821abc88b91b10096145c34f420b841618a492d8659126e186c951420b8c52496c42e929d10ba082c4f282010c361abc132863e93cb279442e92910c52496c66c8b05253d33668f4861b0cb2236c16c86af222e430c28b8c6495e70a0c61a485d918e4a4494b86f1a422252a105c20b0c52496c94e88c70417279494987ef2522082c1c092250de112ee14384bb0ae91bc67798af289770cf479789f315c9082e94892930f462794314925b041612ec66c929e897747a494f84bb0f061c3c582885c89774a7c8f48561097613e45828b1511b612a412d88211c22280c2ad8018897712ec94f420ba5261e8c94889e50c52496c44a8cd9027a08fc043816f085e4a843bc878315061c3c663820b018201743784cd9827a08fc043842f014e30dc944870512ee2a0c66c8470a5432c542548561097613e450188dd1c222df62ad87d489772c5425d8a2b085e492c6c48b7ca52f3bcc4f24af392963f9457952958c3e074410e5293a52210bc4f292951de64a4c480485d926a186c4498087047e21748ce80a103a20b6412d821ea52b4a5494892a1252e2792950c42f0cba3f9437c52979de6252a94ad29113ca18a492d91e9253a4a5c94a92a0a5474304357911725363982950c61b0cb2430435791170c7e213428b8265231a25c294fc61b0cb24304357911725361f3a94ec61b0cb24a72719c2871c654a7686086af222e37a494dc51725330b7434f52978e124a5444986af010e08fc767919ca52b10bc949c6490df14a46314928f24b5384632c929085fb384417e5291a08e096c60951e98d4e2b0e56191e91ca54a3e490928d8cb2186c86086af222e45e48bb851721854a2e09b852ca513217471b8dc4973b187c0e88b9ca4bb2f6c6f9510f8cb219e4887867aa3630b6c16e804aa2f30b6c8bc49e58c52496c32c89e50d7646c46a349e593ca231c4f2894b13ca248449b921112052796314925b0cb2186c86086af222e279428b8de924ba45da4f2c6af2182430c16e89e510994a1e63e8662a50b248449b909d129612f47f28d5913bd4a0e32c80d7094233fc13f49e58d5e430486182dd000a45dc00387c5229e10bc4f2528188f61912937d26f05e949fe363847b085219147038e72a4b7496c4765251897a27c450b8a8d1e5d479635b865524fe445c63491e524a149fe32a86b70d3e445c8f252778caa) (ReplayFast.packedGroup 6 0x62e03d809d08f61b1c21486450c7a187c540818b24fe142c5974a819552143c08f8554831701ec04e847b0d8e18f430586070c8a3554214865916922a042858e7324da062c2ff8bdb9cf628725a4c6c70cb249c42e18a612066034473880fd04f52aa6784900905d529b614d827e94d30ee41f44a459242240c46e88c7112a2146143885092c705ac10e47438ab6013a139c273062b156c028427392c60d3c028409d80f649bc32c8273252609cc03d8d550cb2027416382c3058a0c5404f8a44862b01ec36380250e860c54210850b0cee101c18d8cdf0b8629848198147051d0c5618a91768cef108428585fd038a0c348198552862b1f3c9118de91a6a30b40538087045a3bda04ec07b1aaa09cc04e8053062a027c33b8a45948a3f9453489539552254c4854a69928a244c463836d1aa119de30f8259146649140574315837e196403d86c714c6399c8af8279028e182c5308d2b0c79027603d809d04e629b43638659013e02d45348037080e108418d8cdf062a09e430b860b093a19dc31e4a93921624e484288a6862b19643638d37062a389c859863e94db196403d86c70bc2108428584070636298c66f8e671a3e298218dc6c7038a40cc2a9849d06363f4a04ec09d04e5291648d8905148a246204ec07b013a027c6aa86c713ba02d492280b119da00dc21085fd0bea071481985cd220e0edc69740b58a16143c01b409f804a31fa04ec07b0d8e39640128743013a109c05a85f7013e07140ac40b5884e399c2e18a610be640cc0a380d10ea6041a04fc57d259615da04ec6590bfa17d40e285c114c240cc733814701a2041c898809d016a2d2404f47438d8e098c6088bce84e729b4139874317b642ea4a9d20912711d0e549827300f635545368659182606bc0d687430c3e07444a98224987b44143db4c13952609cc03d8d5514da304c3a1cec30e85304e0298d550cb21b1c30f81d105aa49140578225034a09e414085f701a24a6a549c07b187a2a4a5edc1cd0cb2187c12a8c1317b53b0e4908913120624fc46e88c7115e0a1c95289ec9a5f0df48244c3d8a16143c6e94a9384e601ec3638a9318aa30f4175805501ae17840e686591efe109c81c4c3d80f61b1c5498c55039a09cc5368d550cb249145bf8c3d14d244542108d2f216a40ca61ec1cd1a5217dc62985cd1cf606848534a9384e642ec03d8d5514da09cc86b86c7258200dc2108f7f0b9e2a4c49040378f9e30b48d3922322ee00dc6f44b7f8392066c13c4a6980aa1782139c07b0d8e0094139850b0a1e374c0de8a6904c219140ca8539035a17f2534c07b0d8e3b3c13984f90a16143c6e981bd004a29b432c8a691e122a7c93185fd1a52064429c81a10c7a00fc30580d104fe204e141881294d306f4287850b1aaa1b1c534863d0a7217f42ff883103220b9e0d0815e84e701ec36380251d9e0b9c02981bd04e609840ca8197153e0544922804f070f40cc883427385ce06f4029807b0d8e00947678a6d1aaa09cc7848a9f24c634a40c881a10b9909ce17381bd00a6015c03d86c7004a29b46aa8a690c7a09cc89f8b7f070e20c41478191034240ca1c3c5fd082224847f28945122624fc1a185a1070d2dfe03d86c724c6173c490894b1527356485842738cb209cc1ea8e2704f90f5632c9103094109ce0de86590d8e498c2ff83d50a8209cc13e4a69837a196430583d524c639bc0688a1da53609e21eac05300ae1964418828104f2064406890f485cf01ec3638ecf14da0f540e68b9704c218243228a9305d6491450e81512066441c3e2800b0fa620dc173842f14d12a4e32c805501ae1284819854103862dfa1eac07b0d8e009476783d505d6374c2108d2f2066070c66f81a11ea90f5632c807b0d8e015406b8a93023e17841ea8c3d0aa617d42fe819d206530f6213854122610f5606b8d550cb21b1c1ea863d09a640cc30581c30bee4a6c13f4c078ada231a549c0d700aa1b1c7678659248a02c42f0812f1cde18f42a2854b213244c41ed85f494db01ec3638a6d187a142c2878ec3222a3e8c5498f09034e298c2fb85c31f8d2a4e32c8c0701a2298485a803f084e2a4c5314fa38a1e1b1c132926d0c7e14e47d18f092013069c2fe4fa38c16181c6aa86591cde034440a90f504f13b0e03d8c3d0a1e142c53686590d8e00949168dd3037a298c7d184d301a23b0c141827f0c16075431e809d0a76041a761ca6d187a009491684f91027248446e88c71026225261eca6d00f619643638ec32012015c21082eb248a423c69784cf09a640cc53090e719be09940cd8c3d0c7d423e21086c71a5e134c8198a610386337a697c6590aa644fc0a484a101fa34ba804c07b1d8629b4804908f222a48a426784d32066203c87352298d8e280c17392b702ae441c02742e798a60a7421382e6a22b012c911917700b634d43e791151859423e6aa86590d8e09946e9926d0c7e181c304860b2452034453088150aea43d48068279093a15047c3500980f6196436380251ba606f45318fa309a6034419b4fa3837a298401f926302a620c40c84ec380f61b1c02a805301ae48a431e90090bc2134c2a08a610be929b603d8ec30a16143c6e982d514da32348474a6d83a2187c32c8a6d1f453b0e03d86c70c3e3b0c960929500ae10847bf8407227a133c269903314c217fc0cc857d102a)))) (q (q (ReplayFast.packedGroup 6 0x3e7c93d869e90bb3b7c8b09085138e3a0430d8655164a4a444f2929f10ba016c730884d2446029c119813d06da2cdc6169211253a1d4415d8e970d3d1d4610287511f212c968428e810c3610d432a908f164a484485386998caa0b8c34c8125094e21d4004833919012c967409085211e186c32a8b250c7e099484990a78d3e145c381509385c61a648d44b259d02421484785cf22c23b7c21a865512a623bc3818517218640748da84a9164a4132847c61b0caa25c434e851705c542164e3861b0caa3b7c2ed9253034e497a592cb250fdd412619c804e964b2c9447549c7886a195426691fb0a1a271a81ccb3504f9402621a90931dd13f4e32a851514a53f361688e849f472cdc4494f6b8ea60262761ca471a853a0674086b30c36195488b8edf24aa273c61689b9000e001491187cf19fe016c7618b370fd93b0e16782590f952cde1b68b369d2f13e46904b3797a608dc59b4e818d66195428b82d3218539c60e789a69c6b0dec2114e2d936236840ac803d06bd35460b2825b1082335a69bc6bd0c7934be17a8331084534ae7b588289a3f027430e8659016a347c28b82dd25223a5c74086a7066f035c16e851700aa196414081cd066e09f268fc0b5013a187435790c1222e33fe2e98cb499fb0b6c9224aa98bbe013c1ba8cf68a630b6c5c8431b8bba0de42c940b58cb2027401b85310aba02d406b812d19d902d65548e59016a2aa4959809d0a62157401b86590a3e3fbc406840907fe103406c840509e227640b281c920860c2671385f8816b2aa404e85310ab2157401b861d0a161b1c71a830918aa0c6c05a837b0bae31fe0b384f09553027401b861d155231fc36489cf0c7a147c7f7847f02d2343a63fcaa9013a14c430a80370cb2304406c8c7e973b2d5467f911e955302742988559006e1874363863d08f62aa44e789d1173a02d2554c09d0c3a00dc1c386c71552491404e8c110a6131fe7f78ad585d60a0218dc09d0c3a00dc29883870636142c2ac855d0c2a196423d863d0c861af456a801b01b23d5c13f8d57077a0eac7038b5495ab0ea41d0801515aa3d5a298c09d0c3a297c04e86590a6a14c402980370a1e035c0969261208e31fc676ce2d009931fe364861d02d216641ba8bf188fe320a298c09d0c3a00dc29c85350d92147c29c8531173b175c0df8abd1a5214fc8af4033a13a00ca418c3b921c114d604e86590c3a297c54092b3006e2e7428780d70a6a2d2441883310dde33fc75a48318cb2027401b8b9d00a6035c09692472566187452f85350a1e14e42c98599106205a42528d571a552e7630e8539131a2e749228b48973b187429c80070a3e175c1ec86c7070e17f229cc409081a164a29ac12d1c5914c628790db000a2d221ecc1a9034a16521c3c5390a7a18f218dc5310a6a18f201bc09d0c3a0f6418d86130aba1564363863d08f60e1c4e789d1173a203c027804d006d2e7632c80510baa19dc88043878d8e187431f855d0c260e1c40787d4870f1b1c32c805500ae01442ea842122023dfc175820f04222e7218dc3d90cb2027430e83870d8e175421082f50bfa17d40ce90330aa6127c18d913e965f22fc46a859b1119291646388dd0b3622522a2d25912410e1e04e83d90d8e187452f880f16922cbc1c384cf0a8a399c0e28a45000e0b1c5538cec8a8b0f6404e861d14be203c5a48387165e291487883310a892916363861d03722fc455e4545813a187452f83d9101e2cbc887865915021b1c21180d70c32074431e8545129602c409782bb14892fc62a0863c87b3196404e92b307b2184c60880d91406203c25383b71a3d203e32c80d9101e280a19bccff066e2d5601d8cfc87b3027432c861d14be0f642ea82f50b26129c1bc8b5487b34acc1ec809d0c3a263416382d701ae196463f901d094e075402683310b262fc42cc8d2ba50a187455a85750302178c31f4d1f89ee0414547480fa36e203a686c8cb11b643549544c7f8cb20274540928294bf10ec21e8b48931b108c023898d0b290f66922809d0c3a30441ec85d514be164a608c55d0fa90f6660886c9248a027430e8b4908762cbc1ec8423000e0dd40df85d724bd304e058814f025d30469599245013a196430e8b4908762cbc418833121e2129c2eb80d10b2a13dc0d283e707be17e25a4c01900361662597c659093a128406b9203084520c6959809d0cb218742cc8593003220c421d80d7150233fc13e496186f22582540c1cd134d297e1bc801a90cb014402b8055087643f424e40339242244c46388af112a00cc49f485986ea2fc2428c25b1a19108e2cc88310b250bd620384030b2509d62ca840b0b31027604e807b0c361ac45e6807b013a143417a910f0caa186c358869b0b9e3a0416e82db04ea4a3488b9223234e016c42685b714bd10068e68fcc84eb01ec04e850d05ea443c30d86551d2e3a043588275222e108a13ac09d00f6143417a8e8105ba0b6416d861b0caa3a5c358869b004a48b488a8407080244f413a84cf09a640cc21e90e684eb129c06c8275062a1862211c2dd05b60aec6f491792362279442688510f9d0c2618489b925910c2612d88648317100c1d0409d80f618a404e818b10b20bd4459850b24fd062e03d809d08f6062c777842924d6142c18484228d971b2c23d927524d1108e23d86cb0c7a182c32c842321c5) (q (ReplayFast.packedGroup 6 0x16dc4758b711342326a351c9431dd624f2345d255042a217434586a30a2e217428a868b18da14349148d5706aa3d5c02747e598ee15d2351c9470d4624ea3e9c5db0d6e06fc92f46a3921e25042d0836d21251a5647f89411276168490f89470c9246ba345c68b0d461a54343860b0c0e143428a8d9d0bea29840688fc920111a8e28a850d042a217434586870d2a497c92a851724e20cf450e81bd00b6488c2d290208d17145c28a82150caa1a2c35b82c90c821a7402d92230b9e1a8a345d2550a1a145c28a84f9042a19549388d571f7e3d5c34583550e9e013c3f287d3106e1fdc3f389e50c9216941b68cd5135602a43eb8a3b12da387c2e88c948d17085421a86550d16073482b8618943b254c31587df13361f6454983f324f51a2e068821510ba495428685170a2a1954942820105b207446328ad113ca1a2c4a9903f0856287401f503f867a0d4481f5285867a085492a850d0a2e14544a8862f0fb21f7c5238a1713364a0c93d9285085600fc1b090bb037217e42da8f37193623ec6f588bea50b0cf41a887c50fa616ac6a94a1d83722872941c5db2326469c2cf805a9f9319547e44a1da4be17e43478a1ca4f7250c488836d0b4a1612938c50d2207217491450b38386065c0d085f893cf16144f38a98a0af0cbc2af4be5a176157a586cb0d0cf92ba649e88c51d5622b21a0c0d510e908565f28621086a19541a08ae90ab2186431086550ba61a6c352927b0b2a1adc10a928295d30d045f28621086a195457484cd093a38548da86b50d3d2cee732862e95d30d0431084350caa2ba485990570ba633da574c5d324e2135c26a84a910ba0d045f28621086a195434d86a50d6e49ec59d928515d24a0c16f9102a5071884352913d250615744c6528591da414c6bf8b22a507188435282e3227a06ac1bd84f0967710d41a0927b17ca195493a8b3aa4f7188402a91a8a4eb1884352927505be059465a840309e12cee1a086550c421a945f2885d086a129c0928fe3167549d631082e3227a480a896c7ef147618ac896862ea4e30d045f28621086a195424e8e15236a49be2e986a4a25b44b42d590409b2f15740264ae9812a2cea22ec6ab23d50d0657492550ba6217428685170a2a13e45f28655196a480c936845d0952325c0dc8341082a497c34781b102ce365c487893b0b5e22aa6cbd2090c5e229c11c88d488bb195428b85150ba632d442e850d0c422f9422e837b09e20694914836113ea0f742fc445d886a15746978cf720be0ca4242845c868349b420a862b10de243c499893b128e23fc82687ef0fe61eb436a83410a52149491e813b1b2d10563ec87e1142e1b54470904d210224d448085290a4a48f409d84151b2d49b635b8fcca4d7197c5b488e8a4c7237c474889b1d6e22ca92ac6a922c1480e31085df02c61654897d12f09e12ba6310855924060d5457451c3942e23bc4b288dea1e3307c46d8469118925862ae8961000d32ce16d91c3009d2f9631084350caa32cc91b8e1521e2145428b8ffb0ba6108c65a8cf71ea6013c06c8be4a46f15641aa92370c3143c632a853120ae385492c90f09967188432a8cb30a6249542e986a505ba32d492c926324d3280c7fb5263996a10d49308c9698fb243c49d89471156487c60485af18f9498602880d9094e0fec20184f102d2070c2fc81a3151d4966310855d0635495632a85310c4208047a882d903a2177478a89e4a46f07545a44cb38c42217432a85150a2e14342e98cb3196a1a3c1849229886a2bfa90fc93b0b6e251a904c5ab0b5a227a184cc9709aa125c0dc842b061209f2901c50d0a2e1454310885d0ab2489c2bc8ae9084643a40ac90bb135e3f4e0b18fb29aeb21346f482871ae93a5e49988bd1d562292740ce9711bd217676f885c95d3145428b8e3490bb2ba442e8e810c36480c35785d31fa5447e0b184f09fa73f4c32a869b0d3a145c17181ab223e2632901c85d0c36195435791170ba64a4465951c383aa4462659ccb3196929b60e68a6ca36f04f444651a98caa1a940928875094e0cc467b513d8bba487a897c55d06f5447e278855d2485411e2e989709d3f10d400481d501b2470c0598a0308aa01fa609c2dd01ae304a574c65510ba186c5d0825b04aa3a7c2ac8df315d22d2274fcba110ba10d432a911f1c2a411c74f85150a2e3fec897803b09aa2f94847904f0c76443a897c3611ea642ec2ef859c9d3f186c32a90b320ae157474f8618a08f385432a843510ba080430d90470aba3d4c82b84d50a2a145c7ab804f13c9447e12a865510ba447c897863b1fa6443c89e851719fd44f632a885d221e3f4c30d843521b61a7c01e8039246d44be21a885d0c36116c2308f9709aa37b40e9806d225e145428b800520b70b7c82d512f8caa481c4b8511f84aa080442e861b0caa0b6488a863b1fa64a4488789e4a22b10d49228f96a21f0b7c74251079f3e1a7a881c9db21fa4552873c2df0d49438e11e887aa1b710d489750a18a2a145c34790a102c2086c10e81d31a9942ee28a8517000d42ce1949056a1630204254845ea14f00140038014a1270fcc334485d8d5e2172847c43520be117a842c7ef142e1e2431a8d6e9f2311e44f74e978fde1cbc4f488b2964b2cdc440485d8c36445c42e49c784c2455a42ed0850c36217410089c7252227924e3c61b0caa) (ReplayFast.packedGroup 6 0xe04220808c931f050482a8fd48fa71eec58b47538672325c0dc8493092e176c06584350caa0b6c88c8cb304fa185419d8e270bf20e547cb408d96761f643f0870d21d21b5484087d712ee23a44a887df1336285c5239103209a3cdc2cf8cc30b06451c1fb80ef09921bac5c7808c8673176c28a92550196217421a865501321f4c774808101ea12941de83390662326c4c790530d6e06fc1688752a0a723b42ed88ef21da0b7c86481411afe3f543ec905324c6197c2db899f117d43260de90c8a1db23ac876859f11d1326e32a8c9a97e7068c0d08bf298e3389c63851039126231446d8247167943ee4a7895111853e6e16f8f9a970b3fe45c2887c909321243e750ed91da18ac3f0870d21d325448ed50e79186251c875894f164142d65f790028617188432a849d20e241ac651901d05c61a6c7fb8f2b0616073c0fc50939cca3206640862ea1172dec43a80d523f9418e2ac92269323100c4c8505780760ee483150398caa3c5a78ac65505ba3c52810cff915b9403e09e8233186d1fae32487eb0e0d387e5e489009c2715642c04c9b85b6491464d4d7d839a446264dcee91bda40e2574cd7d0c5e1f6450b866115d132063f0870d23b50f3e1e783c90a492e9e2928934962f013c504c375067527961a6804e931f18842ce8c808fa700ec1ab80988f8316043ddc55d009d026604c8ee888bb24c444788d7174e23f220ac62321cd0eb621a87d2861327943118d34842b05440c840cb861221741d68b170f760eb435c8655086a0c24266849d08ba282410a91c7082a1f042ec906b237a46fc8d984270bda032c169803f06460a9461e47c18d72195421a84cd093a473c3508677194510568e386b90caa0b2406b80d1211610521d6c3090f7621741d6900f11d90eb632a843506121eec266849d075a117410a90211c261ad470f84270842328c1de8631239e46d419c803f0b9e1a7c886862316761f643ef87c11336326c4c789392492242a709c655086a0c243dd84cd093a282470f84211946384a810c3090f76403e32a8a0901ae10d4266849d0d6a387c2138421077a43f47e4c2db21d9387e35a86551412133489f85529343055c2e1857c8f7721743dd830913422c5e476885d23ca182c35b91c70caa0b2435085d92299268642e87bb11da1eec42e82151c3e251c4a0890f061219544d084a9192e2b4446c8fc9162e24ec88690fb18ed2c5e2d08b169f9323fc4a38649118643ac4224e1f86121aa48f54ad185b2387a3e8c2bb18f51eee3dd8ad109aa3f2479584d70fa23fcc10a8309192e136425484350caa471c35b81c523ba16d453081a1201e40842e785d916f60b4c18f82270c5e1f643ef8a171336198464d50218d6e19542fe925f22f60fec4ed4fc98f76085418487d115a2325c26c86551f9240843f78a3b0c5618bc1138b3b0396009481f814114c2055c2be90a903f540fe0e18151032d408626b8ff309aa325c26c84a9086a4134332910d02ae156c1418bf323f93f2656884d70fa223ba3ddcad109ae1f447f982150612135464b84d90952195466a86b7038a16243dd91dd0b6a298489686608f771adc2c489431222236c462836d0b4a08bc3dd4cd59fe623bc85287ef147618ac317916f0b4a23cc12088b68fa30c245688c970fa20b2432a86b70d3e182c89247d195a2135464b885d0caa335422c87d1039a314c85a901903f20b643fbc15104d51f465688cd509ae135464b84a90612085421a86550fee0aec16c89511aea18bc8e083550fb21f5c50b8977207a1f44775c0d9101e481c25383fb0bf2066c54747f7842a0c2432a91011c3e25446ba862f06aa1f6450b87e70fa31f445e587f699ab217456884d7192e13642548309042a195466a82bb05b60b7416c8eeb1f924704874857c9f932cec3ec87e1142e1b547e48c0911f6192460f8c090cc20a2449791a70b7648f41f592baa013302449c4fc99286244448088db127a0db411a8cc29dd7085442e83090caa35d48e092270afa156c87a8153151e1f7266ac215061219548808e1f216a335270fc6550402188c0e88f510502176c2ec80d713c933564a8862f19aa181c9138d759aea254431787d9142e466a6bac95112862444799893c99ab1a942e78cd5244e156c3f387f7130a1f4266ac7df13361f6450b919b1937250c48886a314f930f621a86550fa71f4c2504ad19342217421a8655220642a4242845e9527470c32f82f911bd2876935904c93430c244b69102882b1a8434f84150c0e4b124b6c43520251f4e6f68ee88d47167c2d2890a8d1735d402544158caa173c2ec9283234e30f442643098a2a1a2c42e8517082a31b418488ec882b085428685150d1613542158c9709b2145c20a86b7038a1f4c92f85ff2176016c00292230b9e29843e285a506da25b43eb8b70882b085428685150d1613542158c9709b212a492a84f90d46176c0dc830924be17e43478a61036210543158141106f058459d46a38a1a145c28a84f92176016c00292231cc2213402585a506da1d3c324862b0fae1f8451d896d0daa387c2e8923d19290c2628685150caa176c16d83088d171a2c42e88ed10ba1a2c28686550d4648a47df835506ba145c28a87030a1a145421589a1106e29824d0c5db0bf206e401f8837819e013a351c68b24aa21742868215086a2bfc19e86a311d2))) (q (q (ReplayFast.packedGroup 6 0x3cda0c5c08d10ba495421a865505fa062c1b986b70b1211742e785d30bb230f425484d9192e13540e28b7b05a61a7c30392271fe623b44f289b7140718bc31590411ff22e2a4dbc7d90fc2285c36a86610cca239c2da82830bfe26dc19149e5927a2314810894288bb1adc06584350caa45ec8c184d9192e13540e28aa516f50dce0c582fd011a032c21a865508ba136464b84d506e62984913857d0ab606648fe89a10bb2107c2fc49a186822dea1b9c45d0952062c046925510ba1954207862313421a942e988ed20aa0dcc31749a183161174254840f09aa136417e885d24aa023406584350caa0b843f5cb7b20aa23b43178be50fba0dce8b7837316e222fa3eec16519e9103e92a885d073d0e664c884a686e72dc4588888c8317023432a837303161adc164869f0c160eb426c8c97038a0a5478a8fc086e7217406584350caa47041d68de70afa299c64b84d502a6067c30a855b15a23bac13c82bb0fb9062e17e808d10ba49543f584d915a2062c1b985d9182613d21b9c85d019602343f58ad103160bf492a868706e5062e06584350caa3a7c0c5437384ce325c21a84f5083e0dcc1cc8f9686e7008c1d2837300350e6620f81c3216617e41cc81a1081e063c87e80188fd70bf4046885d24aa10d432a849d0942280c06b90fd0fd63a742038b55186a13d23f5c65510ba023417e84350942035c50192551ea23fdc27a4753928e23fc4488c8f11b1062e40780d90316129a343c65501ae0b7473786a489eb001c345418b883e062a17ec85d24aa023432a85db238e117425484d9192e0bf47f98415073e29842be8153204e23bc74090a4873f23b482a8b3a85fb117464b81b909b212a404691c70bb6217406592550caa14c416d8f510d4a181c30592271e2e0a0c71390f50bf210441339115073e065c27a89331186251c90f88ff112204f417e44f5967605043ec8a1721e1117661e808d8196195428a8517011a00142ed84f51aae11740e780950ea6325c34381b918e21adc2fb468790ba032c04685150a2e001427a86550bb6355c22e87530d0e1fac4d0475386ae3efc7ab908f019e00fc0dc8bf31aed117628a8517011a00142ed845d09b2325c0dc875310ba032c04685150a2e001427a845d0d0e002465989a189520d6c27c925516691a1e64b81b901960d6c2ed865513c9117627a8d5701960d5c28a8517011a00142ed86551f7e1174067803f03721a1c35b85fd0736423a343c5150a2e023400280cb09ea0d5c32a8fbf019e00fc0dc845d10ba0d6c6ab85db211e0e6c6bb85fd0b6a1a3c34381b117de058c93188ec89eb023427a89a1039e44cc04a8c9718e221224d0c85d011a13d428a8517000a176c00484f924aa268425484d9192e32cc53081b91fe615f42fc85f702a6104447686b7174e2f966bf862e974f1f643f08a170daa42945d349a18196176c00484350caa1174774809320be29841de857d007a10947a7815889eb145428b808d000a176c06584350caa13d40e79133012a325c24b846100fe31c40dc8d5d0c4649740b389a1092513d628a8517011a00142ed84f509b2325c0dc875317c92fee0b38bbe97cb145428b808d000a13d464b81b9001232cc25485db09f2495442e8655166a2796311925d05be059c0d844f58a2a145c04680050bb6002421a865508ba13d435b81bf1a520ef48ba44f58a2a023428b800508ba13d24d0c3950bf113d642e808d0a2a145c00286551dd2020403680710f82188c82d925c88bb002492a80cb0caa03647ab81d505b609ec1de842507b641445aa408d8a2e145492a80cb10ba023419e835b069a1174634882d109a13d48d3801b0b3e1f4e249805a88bb032c4f2808d811a145c28a80cb0c62117485d882d0036429c24983a5084a00fc4d087d29093055c2be47d38a2a145c02d87cf10ba31a427c84350caa469c5f2903716e234d43eb823b12ee2a0c42444938ba613c222ec08d0c62032c22e874314c2299a22ec08d0c62145c065814b1a9a217428a84f924aa10d432a845d0952325c24981b90fa61fac5fd86b705a20a941914bfb966a188c0e5903705be087c7cd8335044e008c1d28411190218bc49989470a4a2fec8264c818fb21f8450b86d5209a2e9a59ac8ed16761f6450b8881209a387c49a47eb85b635f222ec08d0c62145c0a58ee908ba1adc0df82d1064a07c4191445d811a3ba40408d4d10ba495421a865508ba417c3e09049206d1f0684988ec88bb020416d81cd0f821174311821f03e209e222ec45d1266251c90f88ff11b222443f5900e88bb2cec73287d90fc21c348cf919d07e6167c22e408d8a2e145492a80cb10ba023419e835b166a31a442684f5234e167c67f805a966b032c4f2808c931f23b44778b3b0fb2291c50b8f3711d20ce62cf8d52813342145b4408d8a2e145427c80cb10ba10d432a808d18d242ec7308de90036429c1d28411084a1f3c1de8b110fc21b5429284a9094a026407a8ee8811b032c046874314ce15e491385b5192e3ba459a8159037a0ce435b82d11ed50ce664b8ee90102217492a83391fe632044c790e69903176c58b498f92a2320219ccded0caa0b6c13e408d8bb60ce426c8c97037202343a9c6b705a217dc7138d610645023621a80cb0672124c42e9255090e1d4c47687d30952176c4c7808d162f0b7c864408d89f2) (ReplayFast.packedGroup 6 0x24f42d891cb0c55062e471818b121e22ac2d7840e831748248c5405984ce023431084f90caa0b6c001818b02ce0f2c410822700263004141838300b224ec47d892f127a223425e8bc8881f24cc4878947243e47b21c1c91d1232247c3248f468317188416d80030a2a480c04684f9081e016449d88fb125e229c46a890b127a10bc2d89017097a31843eb87e115061b541c18dfa80b3195404682670a2a480c16d86210006103c28b818b00b224cc48789470686432c6204059a41201620c5cffb0316108a02cc42f039a3fc427c862b0fb21f5c50b8a831b8a37ec05083670abe036403f8c0101020a0c02c83431edd157e7f887bb009e126e24d833a881f247448c891f24122d02133c6210a2a02342078aa909ea099c2af816705be074c833455f91c623b445988e91192226c6bf85ad1d56350423485b51fe60a0c5a942678bb606f40b1855f031e2c5c133455f8bb6057c0d881a10d1e17da17ec8ed1fb2237c45982fd08d513d6004808d0caa0b6c06c81d500062e7413f440f811a1454901840f08bb023447188ed11d21474470440f8c420b6c001840f03a2059c833440f881e435c22e892f242e4aba22ec6490b6e3a5c25e8ae918f9103e48e88f5123222e47ca891e879718840e5905a86e7023447143638ab2108c7f883751f710cbe4af8db90da20f2c292430b85062b9217ecbb715310be67fd8da083170cbc1b1411b9262245c863890881972e5448b408d8196023428686b52275036e00489a0811b495406584350caa023406d818b238e1adc08d835b069a0d5c17c8f2b05fa127425384d9192e071455289a1237a406c191411b811a062c35b8655238e036c42e80cb24aa10d4318830b0952325c26a81c5054a2a941b9845d16f6173c169869f06460c7c30381310236089c12e9227094e008c4c883a50822103c499893b128e14bc88287a0881f18bc3f086d50a5e239a1b9c2a5039a0b2478a83398dae0c8a185c08d03161adc32a80cb01b618c48e38435093a1284677830b08ba46d42e983391e56391a19cc42507b645b42ff83a5038e008a185c0cb0d6e471c164829301ae1e747be86a1064643f401185d90bda482a0c5c0db011a032c21a86550316136464b84d506160d6c1a6845906e60ce40e5903718e247c420785d30abd103e31180cb086a195420a86a50bf2407420f8b7a8673023406d818b192e1354065830b08b20dcc42e925506b60ce21cfc1410c590dce42e81cd18a62b4480c87f703f10c2e0c58c9709b2036c1858a6110910c2e18580cb01b6062c26a8c9709b2023421a8655073e188c81b83730ba6176c2ec8b7b05c21a7c2f4833507420e9422a802302a240b21b9c1cb0c46135426c80cb086a195420a86a505c22dec207925d012a33d43ee8372881f136421a91d909aa47f21cfc85d24aa0c2c0c5833989520e7a185c0cb01b6062c26a8c970952023442e92550caa07346298ad11e2a3c5c207830b0bb20ce2207d1c110910ce60e68c531e2e12a4185841f06724064638839d833217e219cc4a9010211541d5802320de070c11385f90b6a0ce459d89331276251c47f889111b230247b3900e86731f643f08a170e1a30ac8ce430b8612012c636884d234e2a5c4d5418b81b6023406584350caa1274250818b06b60ce4854845f073a0c2c85a86552152328c02a80cb06ae0d6c42e8623081e09ac8bf882b1015103e651805720fe00fc0a881c31ea90c2e32a90a9086a1284065849d1946004c02b835706b618841858f7919ea41c40e58373841e20a219cc435011a404c0c5c43501b6195404684a1093a217489986311dd202040c585d30bb6176419c8373258a156c82b915486e71f0491790368673217406b83090f9e012c6368e61201e290c4d5418b9dd2020432a808d10ba062c8da86a50c461f020c5c0db019618c489984350caa0234250849d039a035c0c592c5062a384c2ad8743066a429c6ff91548317023406d91330caa21947a884350caa128406b8ee9010221740c582db196a0ce20c5cf51086a195425080d71dd20204899849d10ba1a94310818b06731f3c02591a718da398469a805b16e2290c807418b839a40e489b8c5281b702340659255086a19540c5835b069a0d5c06d91c70d6e0be417e849d094e136464b81c5154a413c4d0804c85fb1adc8358ca3083e2a942fa81c50b990be635b80cb06ae10d432a8e67059241e424e84a7192e071483d40db8196062c1ab834d011a10d432a82fd01b641ac2ed85d9093a136484540db85fa032c0c5835706b6217492a808d086a195406d84a909b2103c31184150d4a40743f540db8316195417e90a924aa032c1a6885d011a10d424e84a11946015419c862320e20aec47788ed05f2036c067805081b70d6c5f780da85f30d6c3ee845f1fe635fc5f287d90fc6415436e92630b6a197c6bb81b315260be445a433990ba032c04684350316195424e8ca305fa0d6c19e9255200a41c4310898e85fb032c0c5834d06b6023492a885d086a195417e906b0bb61764253880f01ae2b4434542fd8196062c1a6835b067a217492a808d1ea20ce42548c970d0e0dcc15d82db09ea0bf43a988c289eb3d4421a865524c232d21b9cf5110ba032c343834d06b6495432a9101009e014427a4339811a25b40c542fd96761f643eb8a47142e25dc597903d0672)) (q (ReplayFast.packedGroup 6 0xb6c8808531011a246c48f86490abe1d0c2ed91c7082a1a9447a87eb0b4a169c48288a116fa39bc0688807902a054c01f47eb919e26ac3eb89770fbe266c3ec87eb18151fde2818ec68fd7233c11a882e8a63023434380590caa18845c885310bbe0b4416f81ab1f66462459d88ec8d0f016428ac5db0d52145476486868e9f49047914687834e17dc95882e48a2b176c35486a0827f2f1402cc08d0a2a145c02c813f0827347c381418b8ab2108a09fc5170a2a016485d80051cc2023427c8c69027e104c426914f0316016c0469177000a006c00a882d0d0e012c3a791a71e5218ac31785a7045e30b46f481c713d51f06315862f0b4e08bc6168a751bd11d3e217859f16e22f6463087e124460cf436a8dab07491a1e02d8005003600544d587d90fae1f844f88a830daa3cbc8638525067a201c911441380b2145428b813f00b631a473084130d0d1a2e6f489fb18591a1e04685150a2e45dc85d80050e9e13e469a92771bd208bc31787d71506371404691771a6a49dc6f4822f0c5e1f5c054842f0fb227c49258a830fbe266c381903b1e46469a09fc059027d022e324842f046a2f2459389ab13961f643f08a3b13e21b546698f2f0a4a022c1e48d8a882708040c5c3090e0504fe28b851519fd0166046865500b204fc04e86b31f9904fe02c82d10a2a023432a818b027e496c2ed86b7037e4794694860b1cce449485e914a827f062c046805905a213e432a87f90bb61adc0df88051a5217dc34e85fd0b6a181c305841108260adc113813f0c5d0ade18f83251cce3cac0d180fd056d04fe21782ef0fb21f5c3f08a830daa37146fd8f25085e250c49a88db06de14942968bab015212fc09f4413922e246c48f88cf0c92104c3178b71044e08e4895891918b62282209c7d90fc2285c36a86630a5a099e1418da48317016432a926c80b3145404686550bb6016404e861b24a61abc0d581a7190613c492f83951579016602c808d04ce496c0c5841311c61a1c317862b044e1a2c5b885a70f8223ec44e81bd02aa20dc0c747c18d2e2202345c8fd0d2e223a343cff31d75104e046818b00b2099c92d85db0caa104c27a8be50c5e089c4a8862321420cba27ac7d9142e3fcc47788e7097a42920c5c059011a099c92d85db0caa1aa493b832f12a2062c317432f8c46463a0c5c655011a13e42ed805904ce496c35488e303160e043ec87d70fc21b5484088eb11ce237c1978a831bf60dbc5238c750d1623a2197cd9f0b7e10445cf867884cf062c1c08059011a13e4133832f10de24cc47f8941123a251c25e842f0c921a1c46184f5127631043f787f30efa1e2436a8d831bf6149491e836f193d1a1e25e836395be370c3f7432f811a099c0c5838100b2176c27c832f19fa13d4343862b02820d8c59d46878abe1f643eb87e1148e285c54186d51bf61a1c3a9836f0937285c4f88649093623ec4978fcf098e3cbc91e83cf25751d4e83a90088d0f24044a18935127a31d41b7859f16be2e3c449455f9236247c5e3891889eb33f43a18d5a8937167c1f9432f8a2e14541978be50c5e089c4a8862321423192197c08d09f2099c209818b07021f643eb87e113e22a0c36a8dfb1b8a42042af832f097a3cbc2928529079e0fbc20b810d19390cbe02c8267011a13e420987d913e21f5c5418dfb0fc21b54840855f1b8a0d9c523818b07022314480894319260dbc345893d0936236c054832e89371454343865505b63fc431181d109ea013c1a7849a8d17167c5af802b0da21ddc4af84172515157e2178f251269104e47a88b9130a247a0c5c08d09f201640c5925b11c610bc209862b092f23ac2d288e088271f5c54188e115fa23aa0c5c18b24ee016427c855f092e24cc47f8941121e251c25e90c70c921e1c3c48a170f46199491e8412892f157c0c581cd05b6023493b80590a2a13e432a842f0d16491413c82810e86013c62984971b3a17041a98a688d171a2c31586958d462434347c5ab12711a2e3ec87d7142e2a0c08d90651882465a2afc08d00b2247422ec91b120a0bf62d28cea8317016404684f90316496c47182fd1fe6335488d8f4920e90bf60c585db0a2a1aa492f81a70006181c915845c8317016427c808d0316099c17e89331282243c4a390eb218e12f468a8c1e85fb145417e855f0c5e13d431189508abf176c17e8be50c5e0d8c4a842fd8a2a0bf4343808d04ce13e402c818b0fb21f5c541855f02351a1e30384f50e85157e27c842f20ca103e324925085fb099c02c82fd0d2a243a17ec08d04ce016427c818b0bb6195417e862324ba0d8c0a08be50fb21f5c541919707e64604488436383a2058471d42fd9aea254488d90750c5e2edc863426785b6437c71e418b923a23d448d8905117216941b689e680b3023428b851509f2195431080590ab2108c1b3818b06c62aa427a82fc831701642ed86210ab216540b3808d0a2a145c4c6800308460d9c7f884f90caa062c30c81cd11c6157c59d893311fe251c46c92051121062e28a851700b218842ac84231ff616f46d040598c42023427c826724ee01645548cfd11d2238c47685db0316103a2afc7d7150637ea207c8ef230e1fbc51d862b079716b444d418b8c42447c1b38f731bf61e1c3c68a170fc2461c3178901046a236a02cc26724ee023428a920300b2062c49d88a71216) (ReplayFast.packedGroup 6 0x39ba1b1c2c91236233c4c088a10d6e08e42d386a10c5e0cde2e78972862b005c02c8655011509ce1178d40811718842e986b70d35005e0468273002e247402c83d5027e24cc47f808b0f0e2504298925b0f42251c32484bd10de0d8c461882f062a1fbc3be87af067a0cdc88685750b823f1a19bc6550c26265c63b43158c9212f426386e684e7005c4768273027e023400b8933123a263c4174273802e23b400b813f1266230c47f862100b20f5404587390caa174c7a886a50fa22362045c9470c92023448e84bd0caa27c450b87af15be1994330833d11860a0c2da921f11da073424d8c6d1fea265c3f240178d0a09cc02c87eb066e022c046813f07aa10bc18a862b002e015427a88eb16e2169c405869711f61d0c44e480b8b4e015402c888d10f61d0e04686550e8605544ec8c51212913d646f862f048222ca00bc62f044e3fcc31184f51016072c00b821d24f2087a00bc62305c23e640028016901718bc90984bd11f2090445e44f59fe620cc8c34315866e1a14139813f011602343ec84f5106e41f40468a17230e072c4f88ff30c460f5402c8655172a1ebc332866111ce1764040833d050616d492886a523be202c0fc8613062a08444ec807f0392033c2fc841d09ed20de0468a17230e3fcc1ea80590caa239c92886130ab621d43cd80d50e05202e32a880b0c260c54250849d019e0edc5308849007d202e32a8ff5206d1d0e0e5825318b6477c30987428fd70cdc09f827301160234342907d07aa174c311865500b21a941708cb51fe61fac3438ff517ae429450c8be48fd70f542e986230caa016435282e1196a496480f808d230e1fbc3be8a3b172a18bc04082270fd620a45f247eba4b2407c31186550d4a0b8452c87dd1e76184c93a89c88d0b04fc13988ee866f0dcc139c08b0402023409f83d500b23d442ec83370611022e046813f04e6238c477808b11bd157e0aa857c8117232404588e68937195406b82dd04f509ce41b808d027e01642af849b04e6236c46588d321aa192459388b10d0a49443ec8b3a8d0b195430989971a3109ce09f88370abe09cc4808e650c9248ca139c49b046a09cc342808b846a18bc3f086d5097a457421787d715061fdc3ec8a170c92131c33085bb2342022a139c9430fd6202c2d2891112f219548808272901708d431787d7150610bc49a87f70a6221cc02c895f101625e615d823512f525b63eb89770df9202e2ec865522021a9418a88210aea0cf46dc8c608937126c4bc880b11b6234c4b688d492f323e448088fb12db310450c8b70901743fc11a862f0fae2a0c24d842f10e624d429887f712be32543b7893d0b3e21cc405490581a246e23f5c3d5011a0cdc426455f811a016448d891f11ea233c4d587d9142e157c3f585a7114225b4482808d0c9219545938661117216d453f8613132e0c523f5c08d11ea247c32487eb12351b9e3248661247a1b9a4b6c08d07aa0cdc8bb455f811a157a4a8c2351a8120de1ea80590caa188441b913d0ba61a941718621097646a241bc6210caa01642e986a50576023409f8985106e263c4a8862f0fb21f5c4bb89910c92285c15d82031a1920de4d085d30c42195402c86a5057620dc4658979110520de32483d50ba6188432a80590d4a0b7465a9259011a20dc86a8b27116239448e248378c920f54310865500b21a9416e8cb507d610bc15d8235135603ac3ec87d7142e2a0c4b684bd18821fdc41b496d80b225b449749a18c42195402c85d313421a924c7c5590c4219544c749919322236a4d0c8db057626464bc8892930b188432a80590ba61a9415d808d11ea233c8bc89ab0fb21f5c50b8977130a188404686550ab231ec45c898f94be43624c2c08d123e24644b6c905181104fe3fc813e8d331ab432a82c90d3e182c89288350ead04fe09f80590c46269402c83d50c461a647cf89ac8d33188c16c89ac827f04fc0468699234a496a34cc13f234a232402c896d07aa239c4758985085e18bc3ec87df0fae27c4524899b15061fdc93b884f11661a6446f8dc11e4623a234cd19924ee1aa491586070c2626b434c8c62930b49dc4a8496d811a4694471453186de14c2482c4a924d11a163428d4090cb1a7c52982c9235521766c189f716bd1a1e0b28fb28a6314046fd44bb8c26297a20ac0811e590f5604683d5013a177c02c865512e10fe62d591ee87ab016404686550d0e14c41fc893324b624744a382db0bb6471c20a86a511fe23643038609105e20841ea84bb0aea276446183e31f8d20be4a38649243e2bc21fcc08d0d0e016432a83f911c623bc8e385db082a232487f88de8e873f8c25043f98a620234343805700b2195416d87430bb61a94303860907f20f54410857519460f8c520482194c2034473743d580ae0f5424e80d10ea7328c96243f98caa01642ed8415238e0fe424d859f22b623ea24dc75311fa3c0c46b43f98c561f6450b8059238e0fe447c8901188223ea1fcc42f0c561f5c54187d9142e1d4c3ef899b07f21f8436a8059238e023441086490936131c41784bd1882140c41bc6610b764aea417c3f3125d2086217862b0fae2a0c3ef899b07f2195402c85db082a21cc49a88db0fee1b4c4af8c950eee202e6dc862b0fb2291c49e8b5f10e61f8436a842f18c20d0c20b852f02761b923a9c75312851d0e32a868700b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196a5cec29d04ed2e560e780c720152e4603480c0971715642ba85d714fe1874194859902d229bc6a5834f08fd2e260e580ad01aa28a403f84a301220f8c01f4b7b972e178c53f4b5d8c3a18f43638c99126d2d562ca85f907b205a20b0c16118392c868468b20961b194c2708b0c95a719645694b41a0de00fa597c93f070203cc59789490b563742597c77d12420e040798b2f08622cd62b6892c965f11340438894962f2484177872f24c92bc640d892c95d3081c46e4ad184162b0e0ab803e8bd316fc533417988c20eac30984390bd233045bc40b98f521ecc4bb87250e6a081c0bc80b903c12aa6364863c952f21e449589350956247a549c22f0b5637c2534c6530cf619e41508a2e9487187431f4a418866277a50cc39306f5280e19882f5077927ae095851a838306540c981c102bd279e1ba834f0749264601f8a2519b5106e212841b0baa26424f2c6150c2e0cea4f1c59f11d5276e2c185670b9e3c3a28fcde31a15146e28d80170a3d27261f384ee831b063401f49b7976e37124c2c42f130a112a0ddc1630376065220dc37708360e924d0c5d50b2526461f285f8931f1adc53b498590f212ac495474d9e561d3401f434b86ea0d2a4bdc6110c1a335c0b28840920b24fc84e892101e62c2a105c20b08f20d6c4cb883c8417241404b8039122622544bd8903130a263c53788dd0466264410588af003a268425484e3192e03e449b813d132e20f41aa87d500fe028405f87090f4635ec2944997886e265a4d0c46508be0d544cbc4390fa9264601d8990931f261404b803b131e237412a81f91323314c478498f931e00e401d8fc711e1263e23b8937130a25ec4818895012e00ec4968d7b086620bc5e1894b09522c046ea863b03f126164bd8903112a025c01c861703963d3446e83550c62118c4968a6b09c610cc4a5882f126d25ee4e889058c0e182c5b0890512f311e462c49058c3e244c44a88dd115e187459b8944835325cc2ba8057035224142fa49738aea337c2ff890587363672438c4311259078e0f1856d816a23c20f1c261118e15b4490825b11ba225404382631206089c4968871126e34dc4a58be1050e12cc0f14871924210c44638f891129212630e8b5c905f148c4968d7b105d20de48185230ca6196465d894b1af610cc417c4af17851f060408743017638dc79a4743925a32ec05a8435012a304454046e79402178c33f4699918e291444a8be30eaa3402345c28713c619de478801711c9195611f828709663c1228ac4331e0d14363608dbc89eb42743fb43c5847618ba087c10f040503ce49091f3127d02361418b76802f195407980170a1a0234823809c86e708cc44842e582ae15da138c9b9105a1a2a079c0170a1a03cc13887430bb246b435082e50cee4012172c743002e143413880f30bb21a8415d808d123a445c21782e5128e46b446c82c911fe0dcc45582311e4a3b621b9c74304e2445c2ec80170842182427a81c30bf909c6079851518da1d0c1e288ec81e7005c286874304e203cc2ec86770d4103ce07980170a1a1d0c13891910c46445a138c0f30a2a1d0c34c837304e1145e440894d1165126e0a9881486e7195400b85170dce182424d865d1fe6237c1b982d3028a35041138a352251126e00b850d0caa001c24d4517802e143432a91d10a2e012a373c8df1b521c0a34cc27101e61d0c28a86990a2e1c0a34cc08d11c643fc46444f5802e143432a869881e71d0c079882f0a2a1d0c3738655002e143440583c500b60c2402588370fb21f0427a48378e8614541e28271011a3d148bb482f8a2a09c43a183c5105e03ce00b850d0caa108488b85d90bea17f4304819d2066154c24e84a101e646e2417c649011a45dc4a88308904316ec374480b8c460b6434f46e7802e143432a86210dcd1fae44e824f110509c63a1827111de14543a18271002e143432a83c5109a108488b85d90bfa17d4304819d0d3340cc24e890509410f1616e80d71cde4a42138c3c505ca145400b82711d5e1c0a138c7eb078a005c286865505ca1a7c15d85150d322b0c138805b23620c248d3896d16e109c600b850d0caa0b9434f84d123ae101c7eb827117110f1600b850d0caa0b9434f84d1024a128c1e291308fd7005c2868bc48a2b195400b850d0e86202c3f5851511d9202e31182df0d3d145604680170a1a14543f588e3238e3ca459d45158fd6145447745df8c42177c34d4515802e143428a47eb8e86005c2868fc885cb182400b850d09a20b923f2c5591f711d0e35a80168a2f188c32a85171959131e2ed832e80b3001c71a4017811a005c02c8655098e027430d86e78ba61a6a342c33106f5131e35780168937001443a89db000a415c1de43d58f1a11c21b1c0d710e90c562e185f8827f07340fc4017827e23b409f801707aa016416491e50d6e1a842ec849b18d904fe00b80590caa04fc35b8588827f0c541b1813f002e0f541b9842f11de1a14794862f11921b9c26391288dcf08ec117887c8d0b3fcc4758af709eb18bc315859f2029131e0e3816d13d50d8e0468059027e005c18a83630caa0b2426386b70d3e1a8430386090bb21a1427a88210ae913d616486b70caa1a7c3058ecd09e91a1604686551946129c24e80d110e113d62178f271405131e16483d500b2195435b869f0d421764426849b81ae) (q (ReplayFast.packedGroup 6 0x12bc30e8059125a10d422f845b012a07945a4880d2026183485441e58aba2b4204cc61d13a2016404c81e5126e240c46e88951cda2c2409e88f10f821cb20f2c1e708f2187402c84a90cde00dc0f2855d086e3a44194846303da18644a583dd126d079625481e50c1a184c0ad803d06c2118c04a87e7101a455476541e582b606640d08cd11d21026601b80990c7607940fa81e9105107960f38037013218ec4158c1100b224dc30e84a903ce026431d8037105607940f584510c3219bc4a583dd895e32f449641e583f63edc30b84631d220ca45a440998506079c23c8059006e18744e8863f03e2079404c83dd13ea1244568c3291d210f761ee803d23e2477204cc61d0c7e089c0f38059095219bc01b84631dd2380456888d3125e222c04c893495a335944a543dda56a0f748ee8f5307b20722337c0370c3a274442486bb1d36183c56882af03e219bc58092b507ba118a568c6bb1d36184434085c71366025c21f41e780b2050c25480170d5e2a5c3278e92828722544788d1f029a016454b861d13a214d46bd814312062f0c46e414d839a1aec3298d47053e19ec73489b28287016449b409b885e245a02cc0370c3a27443638b970c7a18fc23d8477028600240f38059158e35548ff86110a6a026c47185b50b8e19bc21f80810299016630e86c718aa2e5c0a1855d15a23a44199863d08ee11ec01b88f100b22a02568c6c70c3a174c2ca816903560f5c1c386a0920b427400b853483cf050c30e86c718aa2e5c2ae8e91066618fc31e847708f600dc0f781e703e6056c4d391f1034217dc2ff85d30a821a0402c458f8b5e3d0a02cce1100b1050e30e80370d8e31545cb89d10c7a11ec02481430b1e174c31f81f303ce07bc23b815b1d2200f48f881a10c1a184c74e85ff158e0e1c2a0849d0a6a241449088e911c2226c47785af0686310c25988e4920b09fc13c81251e11163e278816902b606940d085f680930dec7ad80570091050e30e86c70c7a11dc23d8b9718aa00dc4e88e910c1a184c30a8ac70286347c5688b550baa175c2c7828115aa04a4026807f0102244c457893f1c2216bc482458fa42a44fc0fe858f1c4e0a3c093852096ab13c40b481a5035634a48574ad18ba643044adc16909e1050e30e86c718aa2e5c748860d158e18743638c55172e3a4430a863d08ee11ec01b895b050607f404088e911c2238c44d88ef1fb216dc0a1495b806e1874363863d08ee11ec5cb88e911c2238c44d88ef15a216dc2d7834312b52c2e50b8ad191d22da44774abb9ad6236a538d02b041120ee49285b712551dee48883431279163e0fe90190536163a04dc09b03fa0abc580858f884e4ad204dc1f10136040c340414d91d2238444d8143868616bc58540599226252c0798921115e32ec49f85af0aca12cc3d887810f5d01262ea8f7e806f156430e8049001201643638143006e29bc0a68cc108fd053602c86c70092178c5c540378092053419487b50c3a01642ac85750bc63ecc0b485b50d761abc7f2836702861b1c7f7877b006e23c20a6c5590c3a3ed45bd814c8a6b10bc672449f869e0dd43da814c828701643578559221a1a24105803e80b301242ac861d13a231545cb863d029a0ca41ba8379156a15d42e0805908ee36741eb8f7f0ba62b4202cc559009218745cb8c55029a0ccc31f8329156a079c4d386470aea29842df85b503de07cc1bc833106ea0d9c31e847f0a6a16542e985d70bca01640a1858f0cb6032408384a91296237484e849f1129163e26990988a6b012430e8b9718aa05341ba863d08fe1564199863f06522ad40f389a70c8e15d42df85b506ce27440b4858f03560f5c1c386a111e214d43bdc94b125a2374490909d112a12cc24fc77b168501262ac861d1692073c5b0804918aa18f40a6883b08f211ec1c98d93093d20ee7ad837b07ae19c60b48274893f18742ac8b49039e2d840248c55029a18fc31e910d13a211fc5be803f07260ddc1ca8ab503de0f5c0028169177e127c7388b95025231cc5c4449f885a10f453843d787b22af20a6c5591d063ed2024c5590c3a2d240e78b61221a1b1c1eb883b0092298401f857506b20f740a68b550baa175c1bd8aba829b187423f8a6e8093156430e8b49039e1abc5b080491f6a16640c585d70ce1012636386bb0ab218745a483d71076073c30c843d0d5e01f4039842d13a2127c5cf858f009207ec12a8a70809313b42ac861d029a041c0f78e2108fe01240b38a719296240c49b88dd105e225224fc5590c3a2d241eb883b039e186421e86af00fa01cc5b0805500a60dec24f867182d219c4478449f8d8e187435d8a9709da1abc6bd85590b2a178c6538575067a0e4c5ae8e2103de041c891813111c629c429443d78d5e1aec2ac861d1692073c307849f07ae031c5ca8129173a2e2665f865a87af127c02980550c1e1abc35d85590c3a2d240e78b61221a298401f857506b20f5c1bd859902d219c45c4865a893f156430e8b49039e2d8488689d103162e7c24f8a61007e15d41ac8ffb19a2015c0e44b9f8b2a09d42eb8004831718747da85d50315127e2ac861d1692024430786af0d76073c24f8255016601fc06680cf0cb5127e2c780910076183c35786bb0ab2073c886861d13a207e462980f718a201fc24f8049016606ac856449f8ab20dec92182f5093e) (ReplayFast.packedGroup 6 0x33fc357886100b610cc1b6858f0fce193c7518de9045226d43e285a10f9e0e045a180a70f161e3c4cd874123262fdc10249b58d5e193c751861b0b7e326431f867908ee29ac2748265038647723c9c4fb1785163e00b88610c9633fc02d836d0866271469a87cf082730345a140b5816a1abc6e940b5800e001453787c5016a104c430858f00b6374c9088de900160e045a2864b0f361f9c6aa847f24cd163e67f8dd2816b001c002858f0f26005c05a879a8b1f001c0028a6f0f8a30b42d7800b06860e0453d84310b1e39841ee84ab0b9e11243bc89bb1ba633fc888458f800e00142c789b50fcd163e0038005001610c453787c50b1e30b2537c007000a0e044e28d35003600540c5805b15a237a49168a6e95a3001c002801b03160274430800b14f6076456884a909661f9c35d85bf1a8e1a0433c8cc50c1a0d7c2ba4ad1800e0014005801b031602744308431138a34d453d804b15a21f9c35d85bf0c9a0c2e30192010e6a0cf42ba860d061619ea568c007000a002c00d818b013a2184218864b14f648840254a7b9ba6186c4e88de9002e21844e28d35000e001400d801514f6488c50d8edf1cc2002c3e78a81895613ec7464a7b9ba6271469a8cff00b620b40038005002a281c537cc2d166e1f3a52ec479155101e627d8078938b27146e94a1b88f639d24e2c007000a1abc632879a934f25e441147a7800e001400a882d0c5e18ac11389a700962714125824100b61e9c6f4859f032605548d349a78c56089c0038005002a20b450d805b0b4e269a50dc227000e001400a882d134e001c0028da3047237a43f6862520c1271600380050c5e26ac12582410fda189413849b78b7e2c6a4dacd550f35269e50287a6932f098406540af825602bc64689b4909326dc317427d84fa184413b4837924212f44a5482f8396316a3bdc77b1c1224aa1eed25f07ba3dfa415ca5d15bd209e1eb83d90bae32da406c2831e41050e065825502851f5600c892a8f8318742ac8e831b2905262a6855501fe05223ddc61d08f610a4363927f2502015c12f8e071efe102c1d447438c3e29ba2d9c3b10ba216ca396ca1b0c591c2e21b835508c6389c2bd470584ba455a337c85f002e21da28fc64b0a3d17ae27d851f91ba005c46841eb8cae4af20f4c4771c61006606582550032016401b81e9125e24dc469888b181207ac3f441e98196095402c861d13a207a427c851f0286225446e8e011af623c441b8a810aba442a28fc0cb04c2095402c861d13a21abc64c85d3208e1a8430689d50cae40144c680531efe0e5492f83dd885600f40e443b3839a0e6632b827e83d3032c13080190c3a27440f48895002e1abc2e9888908660e643f787f30f121b54235852506ce10442788f7f034a17f21ccc037076622320f4c0cb04aa006401b861d13a20e6448188cb002e1abc2e980a703d223dc79a85250f0e104450b85f50b6a342a1ccc0cb04c2095400c8059006e18744e8813d0a5207a446e88c90d5e174c32b90c107ba2dd20f4c7a1142e1e8c3c4865d175614543008661027f384400b883a81972e8447880cb027e2e8402c81e59a3e35ea065c037109204fc30e8ba1003201644e881e512960e6446989170396147c3f7877d0f12032c0f48dc48a3f016401b892f0767006460443998c3a27445d0890300322e84424894b07320ecc2944399806e2e8400c87a1142e302449f41e98102028480081f91ef2209a0f2c94b126e240c44a9205124104fe5d08059126e37e401281e5207e2e8402c813f1af6121c64b84f903d223c209fc3990c3a21245d0801913a2252c48188dd112a04f45e185290c021e8c3d08709142e403c332808111e20a0c09f439983ca37e4012861d0c7e21245d0801900b200dc4e881cb1aa205944bd8f3b0c2615740ca80130bd613c492183991af6252c49b8903112a24b4708813d0a3d07965d08059126e18744e88ba1120600dc02c8019174237e40f28d7b115e2ac444a8913049204f400e8e2a880b24b4219882e83cb2e8401b81e50aba1014251c1cd11e1101621a8cbd134d079641587d48133365c3dd80511969006602c80370c3a2744254809904aa2e8442481e51bf21014415801900aa19bc21a84a30e0a328c7024705926e240c457893f1562252c44a8913049204f400e83f3160d128e84f84a3145119be04c825510922e8402c84508033026412a803703ca1014415861d039602bc4e282210baa00641bc8cf6880b026412a81e51bf2009430e88491742072c254805913a23dec6a88f3b257204a47b682e9080a11466b3894a83cb026412a884900b207920f3c82900da34aa0f2ca971a3e41f204cc059013248441308849126e07940f384511a3e2a5a228c9c70952252c25781e9932e1d0c49690bf1dd1079e04c921111e107966ae8059013248441308849126e252c25e892111e2146421a81cd0cb2269c2ae8a7b101902662548059006e18744e881e70cde026400b8ba10d5e32642e98edf044e07940f488e70cae43045da83dd92e23dfc16e83ff0a3507ae00b892308662a0c5d588e709f2195c82341e9802e18a426184c1095e3284468892510be222447b88a30b5e007409e80a7017e1c2c382876712ee0da458141e5912622b449a890111b624ac488813d0a2a00740538e38813312a40f3866f129612a40f3809916ba))) (q (ReplayFast.packedGroup 6 0x1654583893f0b320dd40e086bf0e4f0b5c47846bf9206231c31281650aba16641ba89130b2a2c1c35f885111e11afe4a485ab0d7d07060b28257004a070235fc2410f56252c478865303a2333c6738224871f11dc3639266836b0be40b7887725563b3c77f894b0d921b1c4898903126e0a1c09e81b51cb61d543d18ddf247a32543938f1285ff0e3c17f41b59d9e1b1c49b92ab1296130c26086c912060be443b813d050e05bc72d875503690be6123822d047e252446e89030d923b3a047c08f018109d613a82f90b310aae35f82ab126e213447842aba2ce0aac496852308821afc50589131426288c4578bf1128a206c1b690870f15284e3028c4e94170aac49684fb0956110435f8a0b0c0e18145ef4a0b942627745cf47cf80aa1f3a3b9c69b0d3a190409680048e2311ac23884fb1565149e12b8a32891712ac49641e58786231c0f2892108f21aec93341e58786231c29389370882122c12d826311ba225448180a711e20794944448b888215b422089050786231c2938937125a35ec255848b12063bd430f8b0889171104177848b013a231c293892d126e12ac2208be48a4f1af4939448b8882290c35e8937078640d42558b3487870534478430b9a3e13b435d830a824b09fc13c812505d50c2e68f84ed029a12a45d292ab0a6a122c1858bf311a50c2e2458d1f095213b40a68a0b174a4aac0b78711182212a468f84ed029a1c4468f84ed029a473429a84a9061621f445d80a70a2a04f446387870f1e1e2464c87910e1e1e8c23f80bf0a4e0e0401086e30c9a1dcc24483c30762105a185cd1f09da14d42548e8d111220fc326830b111a1f343c687f718250c2e2df830a982719343e692010f021e5c1a2924b1f3a3912388c8b511963a3444146e196b21e1a245cd1f095213b40a68a0b174a14d4955816f117223d448a88cf0452245c42d88871a062eac09e87870f1e1e2493387910e1e1d043d1847f017e2d1c72f8527070200843708711192a03141f6848a98232344458887f086221a25f9c8bd1d16222a5f7c8bb11ee248c434888897cb24b42189034974f0b7416d8004974b13e468f84ed0ca6079430d8c630d3e06bc16e89a50009282e68f84ed04c60a6469386bf07ce13bc07f8a0a973f2c244634b9589b202725c5c27b224a03e401f40938126013a5c4c8a11232350c48d4b7b839640041f28ec100da41b462b90f306aa15e21f2c559156a15dc1f28e02829745a40a54b758d9a4612005c2d305a2002a1d0c375069a0e825aac4e31ee12d2604a804e887315dc2ba815706ba00fa21bc439086e013a211c53908452d06163827895230b1c002474d912a08ec46e43db887a10ec02741bb8ab2316a028c05103da0f941f381bb012a10e423141bb837601440f683e507b60974027855d086e28245aa81f50677009475242b78c4a3e0c7bd41bb80a209740fc80950376013e026804e8377097402881ed07ca0f9c1ed855d086e282419d845b004a0de40dd800504ba032c8a8848483db09746b88f2b1681014612e86150c16073c5a48051056e0d541f28e7b0e9a07b454842b78c16073c30a8b490c2e09740e382b707b60f9c504846303da4b1a15bc0510f6a071c73d860b039e18545a4861704ba3cac01f903f004a0dd450485931a5e178c15b40518c22260a027c051009e001215bc327023e0ada5aecbe10fb2285c330894a95230f941a6803f004a2a425aac25d03f2409471383e508c511962428464968b399c163832280d73b3c012806a961324142a2898924ad2c1e2eb85d500092c0e2a985510852120a56ac6b313b92b4635c8fcc94f700247cb4a6f8b7e29fa534c43113bd2716481865711bd12463278001092240da4dcc25322ae29ac38047dd85be0b843ee800490c316ac315484d8ca629a451284e7054619f2416c6790aea1fb61f18a868fcf0b8400247d3a00a1a74206869e8f9f015c17547a784aa07e20d0c1a102b510fe01c8103087d1e6e0e6829f0ca639e431b4703853e194c33d867d144a006e07c9122800f0abc33d4005905a374c00380050036002c3e9438b8b5a2bea05ac1e103ba03b4770405b803a0e2a025c4751ce9002e6e98007000a02d4005801710c210c40258c2d00b631b42d38b630c5511f63158b510fb102d602d8c6d016a21343d389b90fb102d600380050c9e1e6c041c6a91c99012e0258dd3000e001402d8c6d0c5e02d43eb804b010611f43e742718ab21662025cdd3002a012c0b7805b18da001c0028235048209c43f640838576374c00b8007000a27143f3864f14de020c38142718c4609c2537cdd3002e21843268dd3002a012c02d8c6d0482005c4018860938b016c63687a70fb2374c4dcc01719722182041c007000a37a45d2828101ba0a7413c40159ba60054730805b18da26e441680170106218469a87cf0f4e26d63eb8a830a291f1625584311b65163e327898286132edc7714015838e374c00b8861086626e441680831a6a1ae402d8c6d000e001400d8015032a064412e8de90f9e029c2c7922306121f4a2c7c429074a17fc2b982e68613311c5db8fc4840b071c67140b586121e6a02dc05b244602d476f8dd2816b271469a8007000a006c00a805b2446286c53d804b1cc2002c21787cf1ba6005c43084ab0f25016e6e980b5070229ec02589c51a6a001c00280170c36) (q (ReplayFast.packedGroup 6 0x83435d81d70c7e089c07e80990cfa0a0c74d8d4703522384474830b10f622847588896861722cc4f688e2841b03f435d80991d36075c31f80db136619f4156863d04ca11dc23c91610b8e16d40d4820d124a361c49f890b0866131c0e484e507ba173c2e98953185e24e2106d1611a8e23c447388e511c20834263856703921ea42728a8307ba206c2e988ea841b226c2d788e083af1aec04c8d47039d03f635d80991a8e03f40e7c61b11e101fe03f804e81fb1aec04c8d4711e21aec04c8e9b1a8e3b3c06d89b30cfa03f463782ad050617140d480170fa63b940eb8711039e10fc76f85d3041a10b403cc8eb11ce239403c88e0841b118c4fa8f531951075e0eb828f12e1075e1ea83871961000e00183d51359073e48280171dca180c39a88c90a2e238a04cc0db0b8e06a435d89ff14d6075c2f380990c361a74631843f0c7e0c1c0d3851b03920c2c76787d28133036c2e38a6b035227fc04c830b11e102660d480db0b8e20d4535853503ae17cc4d981031c4e12a42da8099062630fc703825f039e18e40e480571ce60832189c4a90a6a231c496864d0626246458e888c86271bdc4ca8b890f9a1e0437b8995162a21ec6a1888e834b182c13f40998352036c2e389ff106a29ac29a81d70bce26cc08180f909521aec30e8a4302860c4c0e481a7034a0f6427888110c2618542ae809906ce3b9403f80a1056d0c4e6bd8535060e19b4772927d04b222c46e48b1d119d075e06d85c714d606a44ff8313061623c406d85c7106a29ac0d489ff06260c2c77281d7039e1aec31f825b044e12a44828c0b0f9a1ce43c3878123aa401c27c90c3057629c221fc69d025a318a189c1d7039e1aec31f81a901b6171c4ff8313087e139436f8711800a146c2ed89708dbf171c53589b301fe03e441a89ff1c4e16d42a08265146e166647588e911c622cc44d88e711ca22046a189f71a0d1506169832289cb33c44d2443f81b60c4c0eb81a9039e171c53584a90b6a231c457893f128a458c2a2431381b6171c71389b301f2075c35d8313208618f453581a913fe11fc47883c3898e174c5e28aa5000a04b434e431383ae073c35d863f0c7a036c4d980ff0b8e29ac41a81a913fe389c2548265064611fc18985fd072a3ec427843138ba635ec5cf41cf8d7618fc11380db0b8e29ac41a81a913fe389c25489b30b8a274412a814d11e21f4c482843f077e073c0278ee50c061f343a087810f1a239c68887af0e220cf41b389e4856721c4490420d829a238c474894515ae23820ebc0db136603e4713861b0c1609fc47840db81b6186c35d86790cf6075c27284db09d20f0c30d8d7b0c3e204a0ebc0db0c361aec33c867b020a00fc580819b0bfe075c2a0820c83af1aec30d91dd03ae13bc23c820d980e19120ebc61d0d76458403d40db81b61aec33c867b020a18fc31e82b3007e2c04729819b0bfe17dc2a091dd08f20e54537807b0bae166418981d714be18620ebc20d03ad0c4e00b8df303ca05a206dc6bb0cf219ec08286070c2618f4159803f1602394c0cd85ff0bee337c2a091dd08f23d84537807b160e175c6cb871901b50ace35d863f020a00f490684e509d20f7c18992b506162e5c15941a98d7616fc36f81a90c0e183431f86790cf604140cd8313007e0f8c1ef857d03124ad20d4c5bf0d7615d40d487ed0cf106a636f85bf0aee066435d86050352493c31f46df8b7e1aec2ff8c1124562b2c54386470c0a194c0d4863f0c7a089c4b984770a8214d434082830dbe22ca608c5bf0d7617fc303860d0c7a19e433d8541241a04148ee803f0736493255cc1ad034a17da359c6570c361acc55c453780a64a5a057c1cb059e188c10e80af07aa3df40b540af859e28340e581bf238e304418f853f0a7603f429b9051015e29840d08c5696c3131c5b04c438c9e2b1a620c64b142e1e44332848d0506030c13e43198bf20c642fa4c3d8b6e229a5c5c3e71c4e2e2a616c7270d39307644b824710f5304e312816a982306fc7e14b618c4616246d48b6097cb13848a04bdf85522e963628680939319f44e4867a96c31444002435386a600fa584c12d0a3529be33c8d990cf506a653785bf13a21aec31e910d161225cc0d481c8966b07242fc4a55839e013a509ca13055e0ac45128a549427193c3558a1296131b0451792b50d02109c5804a55945e0fd2509c67b0cfa172c51740918122013a172c5cb05c9282e1c88fca940b05a413a43d58a220f52428c64f10311c9e206851a8d7f181c3058b6087ab144c00241d583aa013a174c37b1eb629520e0cfe908b501d6204812b000901b6478816503823734312806d044a0ba47b680750c1a0a02174cdcd0c4a08942ca8b07015b02b402742b787aa1f32036c16500da343c3938f8f000901b6393893f00da07046e6818f112a096c4a48913044e16ac31687e30dba095c3d5894b004a0aec4818165160e13c415b8191036606f41748d551c3224da15bc2e7031233420c7c16519ae3cec0948f8109e2063c7ad80252166057c0c9418f82ca13c46878005037a4ae40c7839705ce17e2036c1c11b9a05941298f791ef6032c4bd82bb025221044a48f811eda13c4036889503f20a0c35f8a05056e0ddc01246bf92063c741268937158e252c7f28e1116c907060b2855d0382094c0e588411ef507060b286250aba) (ReplayFast.packedGroup 6 0x2a7c246848901c625bc473889d0a4a03141f684170eea1c5a4b7c96f149d2a7e27d88e7151f11ec64c88f0950f238c00c809d11ca12cc218825f0d922a1c3f7877d08920d0c470801113ba3cc46bd9006950f12cc6044a79838e1adc1678a0d14f629e408e8f7494f70b3c12b831e802b071c21482050bfe16fc2e389b313fe2dd40a3840d1b7e0c8c0d7801494df298c2df895d194e1a040a98a2e845f22042c788e3000623243278ac7116608bc043801711ca10c47728e4a8007193c311800294bf3b9c5884a379816287e772801711e1075e04c88ef0c36005c4728c99179a11dc47088e31102287c908805903ad287e32a88b293ef157483649f38c1e18341a78a0893db02b4063807e93cb095c4bd49a58d4e193c5624995886e18624c5cb91089504e60428138930b11044c240b9846e02e2408c4371021261e52a91f492cf034c676496187b6404a286c4e10a1910ee0e68b9c83a710ec4b040cd92ce0372027c0cd009d031e063804e81a7034c02740d981b2013a03ec07d009d01ce039804e81bb074c027400980120372058c00901611a5e57b869692fb12cc471489d895648ea422c92b09f624d23c9c4330f2520e60408f1a902338b41968da0901f24d4480813d1125199e41c90a30ccd01de03b80b08f374244841846f15fa029c442467d906e24da31dc4bd1625033e067804e8bd702440fc4597885e261c317449988b24b0c64b4495885e317c31740958206135c04a879a88032d443c34363850e21121b0c287086625f21a8c12d13190bfe4f98b1485d70fb459f42e7886a325c22d845f1f7e0d5c2cb41e9802e244c4a280991296009417f893f0b420b9c0f482eb0683459453e42e7802e244c4a2889505ce237217fc017112a251417f88dc85d7009400b88951226251446e82eb05ff48b417342eb802e244c44a88dd128a057c173cb37115d088e00b8903027a22bc1248099129624fc04e861f039609541f987071046244c00e80c1010220a20afc57f002e24fc04e809902be11e448985a112960fcc3db8fde82bf026400b857f013a173c0e087ed02be098412d894b118e3844111415f8132005c2bf809d0b9e0704321894b05ce15fc04e8017127e190c30f86050c1610d444a88dd12060bac6048b6909520a0c22d845f1f7e41bc04a815f0b2d0bae119921885cf187c2bf809d0b9e070400b88c7127e02644a587ed0b6e088e200890283d315b423b86c70c8a15b423b826103d247ec26686c71bda404431e41c184c62f3c36481c708f201ac02b925e80df01bc027419387e61c1a0afc351009d01364cb804c829f18546458810809b18744e7856d009a11e401284770132005c3f6814f113a06544a581930c76057c0c881b3120622544638937030e0a1c09e82fe83632c1c278415f83120b9c0af803d23b9053e026856d02ca053c0cac67d10fe22c411f88ca832706540c981c302bd053e04c801708ee1fb40d888db157622c44658071029e25920d8c01701321fb44a581871cda30a2038c5eb11a50136038856d0c3a388412d8263044e204c04c80170fda252c2ea8b07002e013427c814f030f240c4638e1112c9053e44a908511b9013600b814f009a32f421a8341094e400c7cb404d81ae1264026414f886a117c6f681c081ab19641b140718ada388412d82631026187421a82eb0362061c00283610b2a164c0c28375009e035403884cd0a1e0702038c04f002e026403883910bf239ec94d8a8f11e101c602780d5086a005c22d8461107a41b4038814f0c32196424a8223025d061e1bb84f1030e12ee20f83a886c3265400241b18ada388412d8263102610d400b805702c62ebc306881106c23fbc0de880f044606c21b0c43503d247ec2668ded1f790bae25d856d0c3a388412d8263044e02644098435002e1fb44a5898b0c1a18542ae8811132a0bac4d28e1506c213547ab908e934b11840408ded050223a445985b71641265640886150c1a005c06a8341025a0a04478498b844e10d42ca8593030a262c02a837b1ff629ea4c5c017086a001454f8379009e334492285b513ea11840408b21116512ee02b8163225e2eba026c4bb06822044654804c92e718744e7489d84b63974566819902bd21c623d8f18887b16540c285fc868310f40048055068110064b282870802300a36bc881116641f47ec8b1c8adb005c2b64327864e0c7c08f86d6902718744f748118aba013a3f6c7ed002e02647f247ed81321aea2efd0c314a6177c3f3c2dd00091f6e2968c2517551aee32486ba8cdb19b453585cb1c1d1f16326892c8f5f21e43c0c7db15bd1bc637889028e3324dc490892d0f8a225225ac6170c26354209cc139096a262c38346df8dbe220c871887c8dbf1b7c121823f11391b7e45a8249112d1aee326892a8917122c490467da39a486c45a40219c1a0082336c6531c9d18e619e8da08c07188450f43af87620eba2ccc4fb09cb0db474c443f92ea0c9a1e1c925086224620d4c4330352241a189c43311a10c2e219892c855b227c57e88a8841b2f4c44d41d791d62cdc44d41a9914622244688b37124d01e621980788133026407ec6530c9e23c206dc05500a6178204cc0fd0d76026474d81d70c7e036c4d9867d055a0c2c1328bcd041a351c2e385b5035223c400b84c703920f0c2cc40039d5e000c26387e68617)))) (q (q (ReplayFast.packedGroup 6 0x56e16582cd000a1b245218ffd0c3e072c0ad4301951e2aec11385b5115a224c1218249049e2314480921f0396032c364861f149a2a1c7c182cd02b72a7c0ad8b7306023f6c3358303083a115422b8fe107d12a7e30f86c90196072c15281c516de052c760800f03cd2a1e44988ad04922404127921f0d92090c4628227150e0a946d34a87951e2aec4568893049e487c12188c50492240436482270196258e30f81cb150e14dc4b14a8f951e22b411b8892951f30f411b8a4e950f187c007905c949f16dc4464a4b8d9a3cac190831f028e28c60e2803e92f30f54350408b8d6e174c31085f507fe0ff4045860d0b2525be20f85f490571adc2e982c91a7d1d7631085d30d6e1b5e7d98ab902d1048e839812300111a2e3038d8c8b331ae45714541828a15021e6d05107a90bfe0e185fe85e3149429483cd146106de420821c818b0bc40db4079846a34e202cc881018a237c02c80791e321a2a062c05900f2166447180c50c3a274436488b30c8a096444088c905fe46ea02cc59900b23f64062888108f6238c03c861d0d16237c4e888b316261e0c39a86d6839f1b245f8405980f21d7402c88b3018a22042cc88e3162a1e0c39a809911de073c71988de839f1d74363807900b216640e788e28ebb2204470868b11be1d743f7859911c601e430e89d11166021c04c8ff311de42ac2da882b0f061cd403c861d13a222cc2cc86d711c520ae2cc88e3018a01e42278dc7067a3644474475d8b32238c03c861d13a222cc39786d79cb246ec464468b91ce0264477859911c601e400c920e8bdf320c1ad8de70bde0eaa2ccc75d0fea026436b88df0b3222cc477868b11e2239c23b8c988ebb166445988810dae237c11f8735013223bc85181dc8daf01e444086c91cb2320c52188c908ee089c81588e7040e1cfc3c685150ced166603c80590dae097c46f85991192220447380c50f2619da36bc0cb00f1145e12a80ca845f15745a440c580f20314471822f089b11dc78c422f91ce026447784af0ced083623c8c8280d3113403480bc839f27744598881010e232405388b3045a238403c8d451dee226a062c22f096619da03cc6d7013a2394471809911de12cc03c8a9f0862220410688e7039e396446f8869018a22ca0e7c8c90dae238c440820d11ce0274472809911de12cc03c8a9f1d1a481445988df039e2742106ca8f00f301e410688df0dae027447288e3013223bc7f984b30a2e239c3638c55110222cc4158b148a2f01e42cc88e10dae238c04e88e5013223bc2598ff3041a23ac85287ef0f12206a03cc20d11be2324440823311c21b5c471802511d60274472843100f240ac1b68b3708e2226c3c3878f245a292438787411166145c2cd808705e630da106c8e10dae238c04e88e5086201e447580991cb223bc46484b320562204012836d08e21e1c3c589f113362c54459922d04191b5e3ae8e590eba187c36b894f88ee270a2ccc59918a91b5e46f86d711c2239c475809911de220409e80b90ced1b5e36b807908f21c5c1ad80230eeb0eac1d383fd0bde0cd4533475d91921b5c44d88eb11e23b7c59288e08e2f25e44e946d78dae0984459826311d6220446f809911de23c41c780171dbe239c47288e1027a02e236bc599039e18fa2ccc6af11e10fd641791df05d7156c5a440b9895e131203cc8f1017201e40ebc6af1d9d01e6478801711ca0bac46483f511be02643578edf1fe6075c03c43f58172349447840b991e2186c17588e911d6226c2d183f511ce11dc440809911de166446f800f149602e22ccc8e905d623c41fa88e7013223bc4408587143e23ac44d85a30b6e1ff476f88b311c2095459b88c8898b13ec5d8881a87eb23ac47882eb11d2226c76f83f511c102e646488b30b6e02e46a143f5802e23942d184330b310bae17588f0878f2bd439591ba85d70bac04c83c707ea131423d88e6898b3fcc30d88e30a46274436b43f58c362aa21e3c2eb0c360f1c47386b117990f1e04c82eb013a239447188df11de148c7f984310df21e8c54f917c85d723a404e88e511c6026447784b311c210c447585b715ad08be04c88ee8217042c3558099045e23b2085c0990216005c472843311da1aac3278a1f158e000c21488b3129e0bac1ea85db1b3e23a4658871f11350bae3278ac711661aac00188c9143e143413988e28217238404c88ed002e239450f8433021613841fa85bf11d216ac57c410b813223b43278ac711c6237c355864f143e22cc120810b05d609cc46442eb8c42443c1ea8a53220d042e47188e1002e239450f88eb0b4a37c2071ca5503f90316220809911de006404e88e50a4603144c484410862213c04c88ef0032038c47084c5232a192c25584310f0e1e243c887a319a61234085852881c70264477864b03b210c425584490896148c4278381018a1e1c3c48a170f221e8c6698665091214941e782eb05190316218809911de0e0447384af0c96213c062877913e21df43ac87a10fde334c24485250cc20f1c59840c5813223bc21888e7095e11241c0864b018a038c3f487f30eb21b542448525079e0fb41a3c3470eba105a071c8ef0862239c25784491e360e04325884f0cca2e0433040c5813223bc47384af0882192c54388df1812238c25984310fde1fa43f9877d0f121d6436a8f1b08920cf41a1834511c2) (q (ReplayFast.packedGroup 6 0x12bc27d88010c5618bc0a0875f044e071c208841f0a4a002c3d08a15063d0f362da85b70bbe10a41e68d588bbf16dc181848f0d46197431587d71506384427c848f0cba005c633883a8b6f1b3424785b51ab216dc18186a30c561f7c4cd85df07da002c35085cf14f9177e24785b70d46197452783030c561f7c39081b3038e30f40168c4c8b6f19746ac801710761aec36680110b6a10a43af8599005a18b43ec8a170b6e07142ce8c6b08ad16de8e386cd07da00140a28cfb0a81166636681c70b3116762718dbc8b3310a42ff448f80221b2a201c5db0bed0fb621085fa809709740e382cf16c22b2431181cb0b3225e410e81451eed003e2db800e802319740258d590cba004490f85b50d5e17d402c83c38d5e187432b85df07fe1dca008c65d0022258c70885d30c4243341d4c6b50117195c32083d50d35004632e8e11011642e432e80170d76004455d89ab0fb2285c41d84af0cca0a242dd83a909fa13fc33543a9a19a197400b86bb011642e441d84af164e4ab40e68011157626ac3ec8a170cca0a2414186570fc21b543c885250a5204dc2dd827f0cd6030c1f6848e81171974025808a8693051436685ed084e2d12045c5b50116258c36685f50b6e0d221c3c513153d022e04585b50cba384400b86b7153e20ec76985f509f212bc01684111b3618ba045c5b50cba384435b808b151d084e00b8d58821b10cc4ac40118cba004470840138812100c24e401195c6004c31285b50cba005c35d883b04260aec16782e105be0b6485c800507d6004490f8387021a20a40cd8367081218bc34d87d70d6a2a0c40b8962821b42e4219865d187a00b45d983a90fb21f5c3f18507142e2a0c36e846f209a043432f82fa870f084c16790b90cba16d457182df05c20014008921f07d60b6415d8017107610cc35d860d155229643ec87d7005a285c54183a9209a141c32f846f021a28e2008c0110d5e375c4ea421395c6004c1c086250b6a084c2ce80110d5e27542fa85f70c1a10241c383d914b20f0a2cec21309f2197400b883b15c6487c2ce88050c0642e435a8963095e2f24527459d8026197490f821309f2005c41d843315c6183432b8a59187a00b42d8862d0fb21f5c50b8a8308d60d9c2ce83d512c612bc82642138cba005c41d8ae30c4a1a943508f510d6a1abc4b1921f095e084c55443a98fb2285c85c904d01d60ea2414c16509e10ea61e9866a842743743ec419b849a293a009c5b506062b3400980570baa25bc20f85f90426066c35a8d588337197490f802d12c618bc3ec8a171c22005c35b883b039212bc0cd8c352099084e00985d50606107c1bb85b512de2b3428b82130d924ab44b190b9149e008c58283a908f2115a009c3030c4a19740098375009633da109c0231435004e181821300262c1c63f80048027293c32e8013255a20a402c921f10ea2c42414c65d05ae259c32b8e1080270374009865d159a00b428b921f0c5e1f644f8882910ea034c4b386591076183c03f8b491072115a43ac7d9142e2872414c2e11c210d96583804709e1084e1b383030cba2b340168a4f0426258c1b2921f0c5e1f5c5418817027d0d964b1865d0a2e4ab41b2846d9dbe38421b2c0590fda197422b842f097a18ec3be87ef15be384441590b8842710a432e85b515c617d435a8e108097174c70840138cba2b3401685b500960d9c1bb8375042642e4011801306ca487c28b92ad08da2a5423d84290d8e113403a83ab157e1532236c7ed014219744b189eb00b220a441d84fb086612bc88e846c9053347c32c843510e90d96050865d1de210cc09f421380960ddc32e85b505960d94562812b04250d9632e89eb04273df4708404b8c4a012c0568ae319ed012e56686250b6a1974583859309e233dc306861513ee059c109821920e620a4002802305024ab420f8a1f074a0ea42fc8af72172072401e83651bf2012c229921f12c632bc59384af10752bde72c8fad243d2b365668ae38ba63562566c65d0b6a2b341cb82572172094c956828704b6487c11380cd02ca189452c855d015a18bc11287d905ae2c2a566c39704ae096c0b28d0f000a2c1c0de85f90bee10a4367851b1eb90e5e0b28d0f019a335c79d8129000a2c1c0d392b9223e0e5c2fc4aa98cba18bc113897b00591a3e351868e8bf71adc2fd48218bee337c2f046cb8b6e24e21e1ce5907b90046357910f0ba6411c30185f505c20ffc67f400f9552192432e8a4f001e115c04e883b0786004495680871ec50046007809d0786197452789390d92192412f801106060db42098c551575003e32e8477179e008c61e800f1576293c49c86c90b6a2cdc181842914361b2c20585f48ebf332c0a043498cba16d4554921f08520c0c21384110d9a16ec4338ed30bee00b461e81c50b6200fc31680df0fbe20843b3875f159a0d2400e8a4e959b10a4181865d005a30f42d88f290c592b163668b071e962a3a554c65d00b220ac7084a9f85a63df2547cb07000a06fc2fb4a8787be10aa4b1c5b7125d19ae2db92ba88af16dc48c43038b6e242a180c6c914850b2e16582cd00090a960e5913882b727c44c2402d860230f4527824921722a3c55d8301149e30f412192ad049e487c11385b502b60c0c01e82a5005a2a7a181c301187a293c127921f04862a3c55d86c9044e290c95685b512c6) (ReplayFast.packedGroup 6 0x42487b4369803a16a41b68a7d152a0e342e78e590822240c2fc81b310d90c2e04c894b115e2254489801d00d224dc43b870f0e821b743b18e5912060c2c3b289450b520da43a54765803a364419e83890e951d8e45788950486114659e88dc86171d8c4dd87650132252c0ec8069149a18742ac8d91194e0d5440881590332016466881d5246e062c3e0880119760b5c6bd830b08a23102526c6dd0e1e02644a588af1226225400e8069126e21dc4a285a9152a29f472c85d112061d2e14382591a020294053874a94571144602483994a223c23ddc945013a2bc23d3c099129624844a2809d125a100440d46398132252c49089f1142e2c1446380591a3e24b479088391e350e3e04087a684b304f412480be80d322bc3dd89130d8e01a42268477128a0e3c5268258871f01a41c788c684b32a5444a406992421b1c3dd8913115e241444a8069128a027454a892d04b2315446342598132252c1b682590caa240a034c8af0f76244c44a801d120a248404c894b0286231c01980870486156431c8da10f060cf439a8069014e237472c8e33120518e6463863914552a5659b88dc84b312cc12c861f162a01643bc8a3315062ef23ddc47b0f752a3e13c82d705aa00123ddc6c713861eec603928094a3347c5f04a4f86c612a422884351bed29063ee825b019a335a51cc7dd1ef528b600b89a58132252a3dcc61d0f720d444d24a1d88f210dc7d3458791a6248c45e85871115286e2ac8a7e942b097c79849e988662e8a2c3c4330b0d268e5cd898692df23dc257890092c7195c86c495381b20a0241cc081107121d616590ad000920e614187a68e17169c64241fb83f6055c516846103f20d5452a41fb83f61c2c0ff48018cb2347c30e84350c311f9e5a4845e8f970db46b747a783961e9a385c6150e16295222cca6b055e13ac5358a2502ae11640fe861514aa1c561aa857a88b329ac0ab84eb144a1164175857a816f13ec05b8f348b9300f42e487148f030f5494c80048ebf15e42be860d0ab6298414b804f04fd176e2ed83d48d634a3c02c469780fa2e0a347c8b1116e21f459b8896865f1a6c19783d48bf7051400245df8cae016222bc45700b116de4498587845a3cfa283c5590ba62efc6ca81811ff62ad222bc4570d62186c32b82db05ba0f544d180048a0b0ca46d044fd9112021c48a446d801612cc528445780b21ac432b90c107aa430a181c4af14810bfe72c82658016235413282ff11ba17ec02c42ff8d9221fc17f8d451486083444c8227119a00742d78ca515f50bfe17f889904c63cc446e42ff91ae234c22b88cd05fe1e1c46e80171036234217fcec311ad099643f88cb08da0bfc132830311a604f400c88d709fa115c46644fd91a6237400b80b911a1123e2ec87e721850c0e23b8c9911b90bfe2368303119623543f6800b04c20bfa237c6c708ee1912236c00b11aa0c0c465887f0fda1ff423680cb116111b63f6845711961ff4458846d11a6161c46e446d919a235c465813d017207a4468430388ae0c0c46a88cd0b4236dc35788dc8607232c46a887f00160c0c22b88cd0b42235c226804d11a6234409e84af1a161fcc36a80710a51115e76f88dc8607099444c85a30032235a17fc7fd1161002e0058a4e801f19647df400b8016115c32e819b243e003c2368302801719740058e10827304f42948c0b0f41002e32e819b243e0044220809d107612cc3f6800b217204e40438780827319740cd921f0d5e186c0088441013a20ec21884b3001e0c0c00590b9255a31545e68abb12c604e45e142138866141c052846e83371974008819b0426384400b883b0d7620020cdc2ff12c6293c32e8e11002e20ec257800b21722f2427f865d1c22005c41d84af0336002c85c85bb179213f433542ff8cba384400783030d6a10a465883d50b6a0bfc2ce8457002e20ec21886bb001642e434b8a4e83371974708801710761aec00590b9051212e433287ef1476066a239cae70cc90e7e261872c842700b41cf419b801642e40cd862e801f0e04008865d001e487c3478ceb091d04fe7af8664801f197409f84330cba003c55d848f06da1fb42098a4e801f123c1b687ed0cba003c4b18213107610cc6068816827313ec09f400f801e4ab41c0800b217200442dd865d0d8e3b3c5268a4f187a00b44a98477003a115c04e8535107604e423985050a0e19aa239c4e5091d003e0078ecf0cba1abc708400f80220e044a9865d005a123c1b685850f6e292400589e92171002e24780110cba002c90f86c90b6e003c3af8303107211dc1b680590bbe2aec12c8ecf058614dc3e589530142322423945df891e1d7c181836d149e177c95685b71a4120e632e800b243e1b246c78abb179e30f43af8303091e2cdc527475f8cba002c90f846d001d1b2e23c8eee8bbf1974005921f04be3cc4708400f8cba002c90f800f08ae004404e883b086216dc36487ed18aa293c77c8aba801f1974005921f0bbe003a2fdc61b0d9243041ea81ea8bbf1974005921f1c22186c95684570022027441d84b30b6e1b2429180590d66195c16481eb0bb21c440938c1715763a34527400f801e258a2dbc65d1c2213e432e800b243e1b2430d83cd83d60162005c65d0016123c3518e110c9218ac00b88011075002e6ac83cd12c6123c00885b50cba005c35b86bb1076))) (q (q (ReplayFast.packedGroup 6 0x17fc66f854911e20d248af800488ab005c03d84a912060a1c618444f8b4e22ba1c6c01700f612a42ac838d12061154087894b089e122e46382871fca3012087c835021e489a22ac01700d2156417c856c871b156400b838d08aa114c2274455821e478a227c017129210442ac807b0952252c8868c970c5e1f644f88a17071215d419e8fd08713005c1c444118ab240cc2698db4871b104400b8453118e1fe444a855900f612a41c68921010e113a229c97300d1113e4a589490c5e272c3ec860113e2285c546844e871b156464b84d9102a054c1c64411802e40cc36681c50b8617dc2ff8ac5069223c21c6c0170ff2252c03489490ab201ec254848711e232ec1a989d90c5e1f6450b8159194e0e262da8fe50cc10d4e64b9227052a0d5406c81d504fd0be664b84d909350b960878a250af901ee00b807b118e0b9417c889485cb01a44578245129101ee113801700f60b940aa8069115e0d4c4a442e59f6e07fc713857680f7089c00b82e5129201a435f863f13de150c22a80cb00f50b9600b82e502aa0da64578353849e2252172c103044e0b940fb861510290b9600b8e270afa22541f1824d1e56240a12cc2471129043e1f1833d0952005c26884d71242043c30a85590ae201ec4a48259092a1fe484b4259960207dc0fe822701022a14317410f906a005c26b8921067a12a495182e500d222bc4638949048a125206fc0df01a20d4c06c40df87b6005c49b88c7129616ec7f28659090e19bc15584a9192e0f8c49084f7020a037c593825903a2075446e8fff065618bc25387d90fae1f8427c8a4912ee1b5429491bb021e3612155c3db0cb225846ab84a484cf005c7f2852304b2231c4a58837090e19bc4f88a170cc219942da8e110b76099c14682ef1a3e005c36786590556156c185c0d904fd0aae53f910d256a2b2c7e34267802e3a1c4904259802e252c68f8949106e1964593890304b2097e11b87d884b307643178c911ffd08de4828c0a84631bbc28d849c84470a1c396420b8d023754104c0971449073e27f889c81d303a407680c08317067c080803e830f0374822417986b20eaa052cbf3122d01a60528179030e231c034847906b6269c1058e0714c20eac2be8425158501a603480a502f2061c463818b120600dc04c89370cfa02740e7889503cf04f46bd863917b9073e03480a502f2061c463818b006e02740a6418b806e026449b825f13a239644d386070c16237444a8921013a2df4053892d1e563cd482587870102056a0c3c099014a01a40c38903039e396423c88dd112a248433e8e8d0ada35ea0c3c099129605e40528069050e061c33e883915be2c5c3f741878132252c3f68187149e23720c3c9a706b61c5c23c8f0d0bde1dd20bcc8af127e062c4638179128a168c0c389030132252c49f87ed03b738443fe4187814a061c23c818b118e073e3649266830f05e403488af0316231c4d28921126e0274159889504861cea0bcc8af0316231c03481cf120608f404c894b050e05e433e8839180905e60c588c7039e240c04c894b050e22bc11e80a5127e11e46fc820d0fda38440c387ef0f5a1cbc2b58ebd03b60cf446e80811e1a05e20e7c61d115e062c46380a500d224dc44a8243013229744a58921120a1cea0c5c18b0c3a27440c58517031601a40a68019145906ce0e5885914a9062e251818b120622bc0d988dd0462029403489370046225409e80a7029a027423c843511e2073c208842518a634c415d82090e7e1c3436a900f216214ba0e7c659013a11e41d58e7306ae015c6298124829b225446e8903126e1014478814d129506ce0c58903014a01a449b861f04aa02644118905013a122c41c8c0b1af622543d08ba88317097c49f8945115e168c0528069112a062c46e82370d96029c4a28905013a38a46bd86350db6302a0c5c25f014a187c0e5818b145229740f3418b84be0b344d181cb0c3e097c76040a5814a231c457891300d2062c0d98ab1112a073c4a28a95126e088c100809905fe252a111c93f122603cc3dd8be90f0d073e12f80ca836722544898037128a396454a418b814a231c44a8069126e244c4578903027a02644a5818b006e251405c8a95125a187c12a809d086a082c5308b7b0872055c2b882eb2211062e04c894b014a231c00c8069014a231c04c88af1562252c44a8903126e04f4489894501722a54111892c814b22bc4898895003a01a449b81d90486029449089050066021c0c58903027a262c04c867c831724144908913126e0aac4a5863b0ef22a0c0e787ba814b22bc44a82431226007403487ed0132252c052893f1562002c57d87a90f621ecc4bb870d0e4a1cd40be81b304b21b2417f80a7132602fc0ee82bb04cd029604c87ed115e225412181d9122600740348937014a062c2da8a6104b21b2472c926711ba1d8c59b80a70e7e2514386878d0ab202fc05e85151b4204c4040892d08a6395402c4259929622bc00e893710ee240c09e89650fde1fcc3fa87090daa1b746ef874a814b02644a587ed115e2254489801d00d224dc43b871d0e361c8c50b89770e1a1b543b18e59120604f44b282591a66377c2dd80a512fd062e04c894b0fda22bc44a81d912260074034893710ee0c2c3fa87bf0ed60da44a286891b22329c19e8355071205640cc91dd19a21b240c58d331206) (ReplayFast.packedGroup 6 0x57e121883e829b27846e5410f83963b72079cb2d0a5102e664b8230813f11d43048a3e80d300fc2718a3c805f00bc034847b00d60532034c02f0d8e027c04c894b00d601a40af892112263b3c44a88dd017218fc52186bf128a0274463836d125a021c5a189891e3502e60348ecf11ba225403580a70132252c4908913044e098413188c712060a1c1c2409f80d6248403480f3013e089c1308263118e22544818e77050e269204fc069021e02e403580f3124200bc76a894b0d8e2e5c0368895118e027c46e822d12060a1c73b415f8ada0aca0a6c02f00d21b1c0ed410f80d60274159892d127e251448985a101e6248404c8f41129502e649f861d128a01ac482861f11ba244c2d0836d156e2252035c02f08ee270c0b6846e805f01ac49b806901322f3c01789210ada1bc405c88c6805f01a4035802f102609844f78743021e18140f482e722ae23c2017c06b118e0534017843508b6117c6f68cbf1f7d053603488950132252c0358bcf12060a1c11f8fe51455043e034806b179e02e63a1814c80d701a40c38895017201ac4638099036a0d4c4a5406b80d2265c03540b988a601ae0c38479004a01a405c82630d92071c50381c1035a01aa05cc187112a01a405c88c7036a077205cc099030e24dc23c8913112a240c09e8945129602e4496806903ca043c0c38479122624fc2d0806902be0d020f2c18708f224dc4898895120604f44a280b903d224b20c3c93700d224840c381e5112a19f41a889030de2231c0a1809d03ce05321a8c18700d2079441c8895120a24dc2298e59013a23744968c0d0a29061e1c483511206061c3f78099129620e433e8ade830f244c0348b2f030e26921a8c8c7122624dc0a187a683bb225446e83630e5607744818ebd1349077646e835108f20774489435191ba2254116809d0e31077644a822d00d2098c1c0847f06c61cac0ee82830d92071c0e08351063d0d8e053822d0e6d0d4e44a88dd12060a1c572822d1da1061e1a9865d107219f40c388dd07120d8c4814389922624dc22987a6830f0d4c12d8ecf0c3e244c49b87a70ab2255c4bd8687096a061c2f183291a910d4e49b865d08f2248433e89050de2151447887791a3e2a0c6bd8e5924ad0d460d7806a865f11d4664430b9fa625e217cc42113190b9634e869b05a20f52133c623065d088e1c38ac483c7071c12b819683b7078c32240c58a720d4203dc8f71cb22342017c56d002e01a4017804d086a13640628479002e01a403d8c97099a076c1308223179e240c04c894b118e0a1c49b84870d3223c465d82bb03aa254a111c34d169a11820edc017013201a423c8bcf120624dc21a894b11ba190c44a80a7046604f447889c7118e1d4415d8e6f1bda11841a680d883232d6c10340c5802e00bc49f894500f601a464b88dd12261684062816d0322231c44a822d014e1ef47ef4191804a40fa0b6c06904c2301a062c01700f601a40178c970132237425489cf1206031413088c7129624fc7f281da818b005c03489cf120602644a58895004a08cc81f848a80f7005c034802f04b601b404e8c971dfe225401281b5207e231a017c02f00f6005c06288f0821f096c01b83f50139031600b806904b6347c1fa8895036a231a03dc10f018a40cc0a985c30afa0cf400b84cd1242252403d80df89521252062c10f01be005c4a4894b005e01ec254893702da064464b82f902a615642be89451fca0d6c48985a50e5a0a0c0624191802e18bc3ec88f1142e005c4a581d102ea1994141826682eb005c7f2410f81be005c4a58649002e01ec06f894b1292043c49b862f0fb2285c01784a90cca0a0c0ba88f103a2099a0bac01701be252c254807b129222bc0b6862f0fb2285c332828303220316478816d192e135400b80df129600bc03d84a90cb2074406288c702ea0d4c893855b01b106462d385b11226379c4a2416d81be005c4a4894b00f612a45758388821f134c5308017115e23c400b84cd099e40cc4a480df005e01ec32c81d102da0a0408789450b4e06444638157242a40620b6c02f002e133449084cf2066252403d84a9058605b4463841102ae40644a280810b4e2a220b6c0df002e3f944a4894b00f612a40b681750b4e25120c8c94b09523f940ba86cd038a0b0c14a8e4882eb2524111890282db005c4a480df129600bc2548fe5021e0b0c5938902821f18942ac81d10cb2005c14080d7021e374c5838b2a821f18942ac80d906f2268206fc83509ba194400b82e5021e067c30a855b01bd00be00b88dd071a2514017894b0ca2135c41a84dd05ca043c04e81530c2a156c4a488af1a2623c415d8952805f0e3400b802f00d22e5404e8a61192e13542668153038615f41ad8025032205b402b81ad08560c52017c01700f6252431787d9142e12a432e8017005e3f9433282830ab6185430680df861623c2062c157093215f2017c65d002e0e344a288dd00f612a422a894901be231c8869033192e24dc490862f0fb21f7c3eb8a170e42266c4bb838914fe15d4457833d0b4e05d401785830b0a344c10383f7022a031206fc017071a115406f894888ab005c03482f90139037e22a801701be2484478865906a5037e22a849b0cba01ec254844113b2197400b862f0fb2285c1c488f103b23f9433080df0ae9126e00b9033099e1b340e285c30bee)) (q (ReplayFast.packedGroup 6 0x154547812480bb026449440438af20ca44d8404189f63482010c027004100a64bf80278cde20fc0f388730082010c0138029029a36bc02e886f00c2210c02f8063090e192c21981eb10c6061c3ed84af0a56212c3d187a1098a1df450b88571dfe216c3328d07130a0a0c1c7884683d70174437845710ed07a6114875083cf017404c886e829b0184421805d10de187402f806310ee19bc22b8863029a21cc353863f107e096c425818708661f6a0a6c1e710a621dc02e886f08ae218c337864b095e2e8402e886f00c2210c1138261108e3c2c0a641e790ee017443780611a9e210a0f2c6210325077604b901883b716fc4ae8be4838316ac37d40e388b2118c1ae83551602038a0dac42919620f541028599038e176400281450a82389c2a941938cae1ad41d486410bb21e020b9c4371bb501760b9862f0fc21c3402e883e82ef05540fb86151536295200ac599002a17144ae4161814245aa0afc2990c0a182c3ab8b8b0cf502fe7298bb880bb02fc425817300ba017c3a240bf82e602fc423816110a6057c31787e30dba05344398d55109d05860b081d1109d058643b817710c6018442186b90c4605841ea81eb109d05de0b9862f032621cc3f086d500be018c0bb852c832702fc423883f16221f8436a915d095e19ba05fc0bf02bf218c0af87e10daa36240c3c4fb0cdd057e0b9862e817f20fc030884302e6017402f80bf10ce477c0408193018102fe0c3883f02e6017402f815f014202fc0c9c70d0fc218ba0afc83f00c2210c129817300ba010c020802900be009c7bc8daf1dc6167c3ec87df0fc2291c4cd870d018202040af81ff22fe27ec0bf842913b5057e0b98ee30fc61b74141815f03b9064612983f4830f20fc0b980611086017402180410052017c0138857030e3dec7bc812901422e6c05f906d0e1a477c3f08f932575061e42b817300c2210c02e8043008200a402f80271b5e1694435876b0ece1c3c3ef80c11dc602048ef886682e705cc429824d107d05ce0b98847048e20fa0bbc4f90f4a21da0b9c17302ed05ee35b82a90c9e25d44c7417390ee05cc0308a79108505ce0b98177909608ec41f4173907e091c126884710a6057e03088430d9a012c43b415d8d720b3c0b089788197169c31640af84a202ba030c06110de010402180270052032c6d785a702ed00c631181cb00610536143923e8197032c0b98847029a214c0ae886f013205ea0aec173108e053442980cb02ba057c0f48ca710e616d432482870381057e0b98847029a214c065815f02f721cc1438e95247d057e0b9816f02f605640cf815d0c2a36842b98b5310ed05760b98847008600a4013804102de05720a6c173108e010c0148027008205bc0af886f029a057695d82b310e605740f4414d82e6057c437817b0c2a05bc0a685b110ae36841a78192829b057c43780cb0299057e41f8173108e032c0bd860b01321b246418e59030e21cc0f2847f02be06420c9c1d5109d057e04c887302e605ec305861502de09d40af8da102d215cc55c4187819605cc423809910e60794431883f02f6182c52e885b085e1cea0b9c17b039a213a065c17b02e6211c0c3886f044e032a0b9c17b030e05cc4374187848a08e442381cb109505ee0bd818710de00a40208043004e4aec2d68176830f1fb401480410086009c0bd92bb030e064c2d7885710e2026443188730cd606d404c88730fda1b2400c885303b6211a0dac20d03ce216a0c9cdcb0e3a291c0c94187844e18740c3863e83272bec0da4187844e05bc06586c90dbd05ee0bd886f00c3018443b4173844e08f452186c910a5018604c887300c2017402f806308ae2e843378863044e12bc0b9852e82f705ec42b85b102ed05ee030805d02f6064c43782310c4a212c11c8186846305ec2ac82310b25064e1188d9482e72fd40b941778c561f7c390806100ba05da0bdc37502f615640b7819310de00dc50e82311b4215cc505839d02b108c62e98876832715640bd8b7d06ea018402e8193108e055c01f80910462061e0c3862e8463089c12581f9054e214a0c9c06100ba09146d181878fbe1c840b9417b830e211c0c9886f046221cc159817b10cd0ace12285ad0716295c6e5417b832621bc0c38847048a08c443986490ab220546538ab50b6a05ec2d8885706b6216c31787d9142e213c3318661050612cc42f8659171905ee0c9886f030e211c12289d7032621bc0c38847048a018402e817a8463061c423819310de07a612280430052009c0208be7257616b40a64193832606d604c88728327061c0af41918052010402180272576017402f82ff14ba029c42b80bf0b5e064a0afc8470fda06d40ed8853107e057c02e805f1cb2212c053819083cf12f470e915c83cb017402f844d107e216c04380c10e0e27c478d884f1a3e217a0edc287047a07063a3923e836b010c0208029004e16d4653866a830f061c4378099003221ca0c3c0290082010c0138187257616b40e088730df63aca0c3c1870102017402f83e5044e06d20e0c1db0382061a0eed23f10a5076e113824b03ee0aa442941c18102017402f81b58c5e1f8438680c1107d061e41f824f030e21cc76b81fd10a60a0c15782b1247e1d5451d8e571766219c42b85591321061e41f824f0c9207f41418b650b6a329c005416d9ae618aa0a6c14d0c59) (ReplayFast.packedGroup 6 0x10cc357860305761fb40eb85b711b50bc635783dd05e20c043018ba123920c1c67842f19286396417888da87bb115c00b805d086621141ee894320ca1e2c4cd8911115a16a452d43dd88ae174c823867107b90106283801700ba115c49a88930712250c88986af1d9e2e5c46d8041118918f632b82dd05010cae2ad832b0ae9161624785850d5e35ea2d7c4530edd141607b812288ef0e2423b406b802e01aa27bc4530a5512ee32b880a891f16141c484f91af6016423bc6570d3e1a6c16e85d90ca10c067be90470c1a0b44169800513aa32ac1809259060e0ba2206c257019a059456d4405848a1bca1b1c377097508f62e980631efd07a603d823d0fad01ee02e862b1251017602e807b124a026449581e911760d8c47b87ed10761ff21b1c07b124a0264495802f00ba2bec3d489bb00b220ac3598b33124d07a60178a1511ee0d8c4938099125600bc3578457124607a445183890c52315431e888911a2103427c8687240a14121b1c0990fa901760f488a300f6249431485a300ba249c4958363003222ea1b1c07b03d200bc45189250b5e241c4448ba1044e3b7c29a84570c52017454b8db312290986146866483d318a402e81e904c22a5c131c457005d07a6444838909ee2e5c27b8ecf117623441c484f713a6241c13182610132273c49588f70982130c559813d06c607a43cf82bd091d098e31d892284c30e24131891509ee222413088bb0132273c767892b0c7a23dc4688477050e1014491813d081a13e45fe86011785098634c838904c624547c8890700f6249413086c90d5e265c49188f71af6249c444813d0b420db4611469987122e5a131c88904c622ec908802e8d230e244e7426387121a44495869904c63bd234cc6911256076422088f7162a1de43c189770e1e1cd429a869911a23b3c35386bd1af62fba34cc23f010e30dc2cd82f312991a4658a83890f061cd44e788f7050e00bc4a681d711a101ee03d84f78d5e00ba19ac479066901ee03d802e891f377c014407b80f610361c4805919764304247869a80f70e2403d8559018a32ec301407b9976249c27c840d08ae026449588d100f6241c1b686871146484427b88ba8d0f2cdc444450599422452206c059079b0b6469e840d1f4a319203dc92300f623dc38b8915240a222203dc2ef00f61a1c358869907120f3450a85590712288c35f86911b2a141492146bf95aa28542ac838914463f3450246878d0e1aec49382010d62241c1c48a2308251a1e34c86290d0d1ac634c86290e2e222450a8ad51176234402e891508ae0e2454b8e8d09f20f3234cc629005e24a2343c6b1125119c602b80530a3517a645588d9112211bc487410382060ac40fc41ff8ab217a40ff44eb86ba17221d3c95d174907fe2df86c30d1225740ed81fe866b0d6c1d383ab07fa0cd45bc8bd487bb1abc4b883dd07fe3dfa0a6c4eb144a0532337c0570bb22cd2335c0570ce119461c4851b000a40a486146458aba2822321c9b30d0229ac0e28326842b0d7410a463b8712253a283c55907122e8435785d30a0e3ed41fe843c807300e418a8199102918e65618fda8c3f064c477461d9c4e118a30dc09705d6478401f45ef82aa377227fc4ff005117ae12981a08b7310dc23145458c4a1a1a032c43700c90aae0aa825319b108562e0857c81ab08541a9400f8cb2035c00781cd050204b45369120801f035406b84350cb2003c26b86ef15a60aac1dc85451ca6171c33f400f801e161600b802e801f035c32c92bf002e003c2c285b88b972bac2bb45b99296002c4a490fb1fca231c6b489028b0b0b1c06a80d7086a19642c288310ddd161632c82c701ae135487045838b7202d22bbc00b0cc103560ea80d700aa10d406a812d19d1151621a8659192e1bbc2318eb50772394c0808e670571003e06b84350cb2151464b91210dde04b4007846312ce0ee401f81011d69151606b84350cb215141aa81d5203a0a022a2c65901ae15141408615244d151621a812d00aa489c2ad80d48a871adc16786a08a5716ec1d445219266252427d80171251057e35682c902bd0e761ce845e880b248c20288f68a2f3c943c345098866303a27bcd21111113262748a6b12ba172c33d44b5814e2eb439e44a39c4a3442237c5a924390bc617888ac882706a41b6876906da104c43d426184c211ba178cfa31221009e01382f0875f009c1d740b5804e02d202dc02700b5126e01385088933009c3a7428d804e0a32148c0270521122e0138db888ff009c264447b804e257a22ac0270de9114e0138c948857009c3694045804e0112208c0270dd500ae013802a87ef009c37443f5804e1b421d4c0270dc90e7622d834d16910e3e04c88da871b37645a443898c3600ba1c2c40d0a410d4e9048dad114d00460088c2686a334f414081270e4d0d0614f8e6913910bfe476859711c50b9e218871e85673a9c8364275852607341648c3284b710342fa423d8a6a2bd211cc12d0a4108c62548700845336fc2aa420d94aa17aa0ffd1dd0d02071453541eb838e29ba0f3c1c5145d065e2bc857d0c2a156c530809103f9061e0aa825d038e065c0c381770049061e12e8155038e065c79585c10afa0d64012400182aa00042be414d9bba054c53540638c420f5c55e860d034e180a030c1cb02ca3dec1298f79108227dc0fc405f80a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c138c8ed16ba080e5c2862e806f43ec3678271040600da174c12f063a13e428c90fb006e40ac5cc42658ab2299c0598a61041e10dc5ea847906b61ed42df86890b6a184430285bd058209940c183750126031c4f6806500fe12a426c80a11aba04a432d80371efa43ec10382718e721d0450b87e30cce0f120c1c0b306b62ad42ac8a671f6a09c42f2818284cb1814308865904ca2824049804f00fe04a413e42c1960e3ea2132c2f5077d083e0808e2700c9062e0c584631c4e39a20c5cded031609fa0d9c4f91af6196486d40b3841e15645338a610d1216fc21b8bd508f216d41ad8da10366025c31884630952389c07c80b30c0a448c47686550fde209447740b3841e156421b8fbb17aa11e41ad8da10366299c530809708c6389c0fc826b0ca203e431885bf093e186403f865b01660b1c21d420f8ab2299c530843706b61894132820f0ba62fec6d08fb51542001404b837513d909960e58da0841f18942ac8a6714c216fc21b835b04ca18646d080970c62118c32d80f90876083c16b8b071f6509962ac8625036e0d6c8318ab50ab2299c0b28159086e2f5c0118265012e2d241a5803e84cb18743fd4219843221020e9c25d067504d621b87e680e3071c18f8a771da6047c5834037801e236400b88d10c9a00dc23a887f11a601c43f487d7162222c409a88db095e342c73e85770b6a17bc44c413590fe003c46c8b111f5e22c2038c017062604d2022c045058100de00b88d10c9a00dc1898af500e104d600b88d10c9a2bd2038c87f119a003c46c87a90fae01c446b85a51f8a22c462188db02362f0444c818715f62352038c7d70d6a21fc466800f11b218842e98bc11132046c1728ed300e201445c2862c8237003c59d88d880e3181430686b5119a003c46c85a50b62235c44c85d3070e071c2de859305d20c6c002404d9d0a0f5201bc00f0909006609a84f6802718847d9400f871e003c1328686801f23743438013001e008c00c83351199006622b80170026235c0078899062601c417840138026014c00783890132236c00c809b119e1a142ac8a1d1409004e04c8b0711b6026c46782650132236c04d88cf001e0e2401b8559143a36546d0866b1ff5003e43f83890236113446980710132265c4e788db1162232c28f809b050e04f44678bfd095212bc02e8435119219640078b07009a28746ca92371fa6004c0e9837a889b046c09c809b089a233a08dc687023618ec469411b8132046c46d84af0d32017208dc87f0d22232c09e86a70132236c28f85230d0e0e2403885290f461e843c48a170f363e4408d46a786261a6600b88dc8d0f233c04d838e8d0b235404c88db0136233c2b08264878b251c46d83c51125195651d862f167607b46b646518c42174c7d98fb102d219c47be464b8c4630b42c4463f8c7e23b2320d0c5233118fe7208e3c8bbf2f142e98603105210247d043419d36005c0e683408b6f312c48e45a98ba6188436b4587844e39944178579a26a1faa0c6c2471651011e21084270d9a45647958a77023e051c023818c8677055462d857914aa0d3c19d40af8d6a06fc2f389788097012c057456d885211d482883d50b3a15540e2814507da0012283d14308c513ce1ad8475085213941d581530045139623a84e302e512d6128842708420b2c52544019cd6117c200846088ef054c6ee440187c613cc07c8998879b026c47a83cd07bb3b7c01743cd805e098c47988fd11f2005c02e84330a2e206a1bcc2f50d090d4621880a58966029204dc26301350bc62d484e48137026c01786af24220bc450a80590cae073423b8379025a0d421bcc3890d5e190423b86570e221c9c20f8f7e85e300bc2209224813700bc00b805d0c961614218837905e2026c4588c0d0e79026e017801700ba0de404d84bd0c9610c458e437985e21614017801700ba192c04d84bd002e0174218887f10fa302c37c8af50f0e1e543bc87f70912492c1d743598db2302c57a920106de1e1c3bc83450fee492c0144307827600a2178c02f00b2095635782f0835722dc043888482ef0cf44b541438e2611ea08dc8b115be232a052c8330aed02760bb87b506b23caa04dc9370d5e110408d809d10f201742c283890c7e222c04d822711f2029412a86551179029644584b511a5026e04d83890d9227444ee80a48237110418388790136161408d8e63028624dc3578c8303560e5411e8a41242202920d5c6af0712174c5d089d509261a7415d820f0356161c5cb816882871104183805d013616141c489d1133a3c6c3bc8a8302850c1e220856c8287222c5d58e5911a5046e08d8143117a0c061c489d082871104180811b1116021c78d87831cb21cd48dd88d28237398c22088f9023622f44ce856d08821ebc02e411b828600dc08d43018ada017208dc441013a0174200811a82872424220892f0286027449888790b0a2f620a1c44102861abc5f841438882050a08dc5850235029605288d282730264020c94b0082115c49a80170fda224c64c8479108a2a5c48f89050602236c56a813912010c0622b8935002e01743c98e8d1202285446242f188ae195c1e684768083177c02041d786f20122020c4571222005c02e8433108a1abc1c482f10082484449e83011286419488985a103ae1e3c5e887410b9e2fdc81e430185e24844462801700ba) (q (ReplayFast.packedGroup 6 0x11a205fc195117624540c5892d015e004402e892909c23a3c6438bb90d560a0c4728b0d017e0a8c1f0854d0aa62ddc3048e7e832b004447b8195122a24b41bb892502e6241c47281e50326249c303836d2112228c0aa821503ba20521bbc8e5031601744948173120e24b40f28f33124d0d2e629835d0af607d42dc418b8022062c47b4349886e3c0217ec01d011d05ce48a847505fa24940b984e309e60cee2e18ddc85fb02bc48a850d1256017449482fd124e167c02e892904ca1eaa17ec915015e10a449686b50ba617d42ce819d0bf90b6e21486b5047902be057892c840f10dc1ce40af802223dc02e892905b6234411a862f05fa22ec00888f705b623443ec87d714922a0c0578ebd125502be103890705b6234435a80af09f2321c30189270f962222103c2db11a20174494801111ee08d435a83d5085232c403188a3124e169c19d87df0fae266c4bb820711ca355435d846715e90cee02e892907aa1ad42148063124e32c445185a7002223dc16d901711a10bf6621892b0676245402e892907aa239465d81e5124e0d2417e8906869307340c9809f18a63c5a19dc05d0022192449488f705b60c6e4a888d085b71ad4289851118ca239213bc5f70a7a17e211cc1d1151e06362828280815f02bc0c682db11c906360578057047102be1ea892c802302bc02e89290d9a00442da85e5062624ac13b84a90636154c5ba818d14c22e1c492431b815e176c49643138bca179c36685c513662574273814706463e142a942778c92099400885b500ba309c494418d802202bc02e8929028e05145308b070635004600888bb00ba24a419d89070b32228c122818d095209dc18989150a6a13f44e5431d9bc2138a0c6c05d1252004445d833b120e16644518245063a18b419d89070d9a02bc0c6856d065e36f40a28384831b222402e8929122a1f645248011031a22ea18ec33b120e166445180af00ba24a42d3831c86771b34057805d125209dc2d885a51146249c0e38b070bfe0d244724337838e298a13bc0af04ee0c7649385d3125909de132805d125218b419b80ae841f10a42fa40af815e083c19d86cd11ca24b4350897920a214fc86940c9819209f2057c20f067609dc3668a61028e0c8c057892c84ef09dc4958925063a017449485ab0b5a241c10288a286770cec2138e6711c90cee141833b0b6a0d2c4928a61052e23921a5c6cd0696228c0e385fc869709dc495864900ba24a42d6928686771b342fa418384ca060a107c05d1252004445d820f0306017449482bb002222ec3eb897711ca0b0c4688ab322d50be61628a9080231b34132805d125224b402588d105f2228c00889270b4e18b43eb897705e32acc103401185f21b34496804b054a1924132805d1252174c3108387066a0bc40df83d512f20c342a9816909523ecc00842f1925a0e1c19a85d305e10cd63668421084e001479591c705a206fc84d42f9925a1b340e38335124e174c310838705ca34a430685fd05f2456219ac6cd125a06d448382a500ba24a42d28187063b017449482650c5a1f645238afb12490c6e492859f124d0c4e02e89290b62169c2d68907124e00dc49242ff838e097418f42f5809e09f2178c6cd0bf90ba690a8f8c85cb188435c8ad11b520b942ee8004813b097404e42a5925609de6aa88e481d318bc3f0870d01d20e7a138cfab1249052e12881cb05960c740a5811d00a60a94609821a84cb2394132827104ee089c02e89291112093411d88f711a20a4c16186cd153909de02e8277125109c602e892904e209de451824f111107060e0886084e3099402e89291112093411d88f711a2072c4728293058609dc67790ce84cb017449488bb041f091c444419580ba24a4317818b80ba24a4126888883070174317892882372f2444440ff857a11ea076c0ed051903d66a0891480ef195c16c80f51ea213e403b40f58cae0b6431181d100ba24a429181d90ba602cc49384bb135a0db435b85e312561aec48388f7050e2c9c1208b65095234b4005835b14ce184c05cce6b08c501de311880500ee23da059c657248e1c9a03bc05d12522a643f086d50fb2285c51d83670d3a1aa449586bb164e334c4b284c1001600ac7da8777124e0db41b784170a5a04f44444073924a005c49f40658ba6156431080c5002e0aec01b85931fa63ea4482837706ea047c16982dd00ee185c0398ec900ca0dd401b855912aa055453f8c5b067a282c1c981fd044e19cc71388e30a9e2a5c224877913e225dc3ec8a71023501de31085590b260dd401b807712aa055452a87e514160f94341843c80ef18847e98fa90ab2164c1bb803700cb0b7416986210b260d9c0628017032a01943dc8ea905fe239c27d88e480cb0b4c16e8fed08ae21548518ec4806f15645338a61041e099401b860b0c4201dc032827b11e1019607c80f500c901de2ac8a670b7e00dc3108fe50c4a182c1328a610d1202cc1ad87b5086e2f5423c8ab50b6a0aec03b806501260dd450480b906ca0efc09683ac8173062c8114077895213645ae83c50cc21fbc5f18a44806f09942ac8a6701662984107843717aa11e41ad87b50b7e1a247dd9063156a16d430c85bd03060334160836706ee0dd41ca8a0300ee024c06381d50172019425480ff006e174c13840378ab23ecc0bf81810bfa0ba415d80c5006e) (ReplayFast.packedGroup 6 0x251c4498901049a005c008843301c224d440788450c5e2f243eb87e1096212b454186d5198e205c296836701ea250c57e815a81eb174c41440e18c46187a066c5d314b21834133409b82ca18940668559036d0266317807680d711641054059864e1a02007c00f00b1010600b8010805f46dc47d400f82720264020809b02fa03d4007802f0fda0e2403588a9114229740ca889e80d705cc09c8263013201042c2809b02fa038401780f50fda003c1c4822b0306246c52e890d111e007403580a700ba06a425785150f0e1e3c3c8870f0e82123424480bd0b36044c62283b10285060e07080f5001e08ac04c804101361fb40c18d1f0a6a128a0c1c13902fa03d4007802f0fda0e2452e8183110a06560358412830704e41c48a5d01ea003c070822b04c60264020858502fa00bc69086351e4a01ac0d4417382720264020809b02fa098c07a800f005e0e244988917114a29744848b37111504e60b9802f079a04e20bec13902e600bc1c489cf0799038613180990082026c01780f5071203844e78301118222e452e868e81c30264020809b02e623d4035817311f200bc47e8099008216143f6805d12de10cc0be88f3103613143c38a170f223da424685bb01c209820bec0990082026c0b983dd11e905ce314807708ae1abc24781731dbe005c008802f01ea10cc370879a82e718a403b801708ae004407a800f0132010454b809b122e1e4c443402f805e20ac32b83890ba6411c35790c10ee60f0c7bf8ba10bfa10240c284f08247048c07b8c3482331e2479a41179a16198c45e828711f103d612a802e81830164476407b85d6038a03bc02f1291017603d87c5002301dc02e89290022248c08c88bb11ca01ec32380f51256020c48a817d124a03043eb8a830fbe266c3ec89f10c0211c4235811709f22f1424c892680ef077447b805d1252004449181191176239403d864701ea24ac041891502fa249406087d7150625dc3ef899b0fb227c4300807711a2397c24c89270fa205ca0bec0f51256046445d80c10fb229240ee88f700ba24a41208b931545046603d87c502fa03d4495807b0c8e04620bec0f5125601ec7d787c481c7118c071835d0ae645220adc3f50ee103d6324807a804f149423583ef004d030602e892903ba2a6447b407b818224ac496815b03061f6450b801111ca01ec54b8af30cc901ee472815b125a0b6465d80f5117601ec49280c11256060c3ec8a17086e40dc08a82eb08c612a45f5866482b703d445d88e5039a23440ee88f70022248c0c187e10e1a065407a88bb00f62494060892b02b610dc49688e503061f6450b817d12c607a41418c530cca0d745b641e983ba017461c917e82b70304495826500ba24a407a88bb00f6249400881dd122a2a5c31787d9142e19944728283039a056c0408c3a82b7017449482650022248c317815b0fb105f646880c11256099403d892501ea22ec008860d0c2a060c3ec87d7142e25dc0be8a97183e239414181e9242a2fe460041e980ba22ec0ee8c3a82fb060c3ec8a170c2a184c02e81dd05d6239408a84630952307c1418c3a822b0bac2b890b68183239407a88bb00f6249449686a90e0501ee03d8915125a017449481dd11ee03042cf8927022a0c6a09bc137060d02fe09b80bf05f5046600886a906822392060c07b03d1023e6d880f3003e0bdc0be407b80ba24a41c7892b04ca1584444807b10762d9203dc1dd11ee0e3c495805d12520044491826500f6228c72b87d9142e291c2d680f508820a244728119124e023c32f8b86811f395c09e87e10daa1c3440f8b0f0a5e0fdc01583f10dfe1ddc17e841680f70e3c495805d1252023c493859f00f61f6450b8c09086e0e3c495805d1252023c493859f0022248c0ee88f700f61f84386816f04ca12a426184c1072a0cf41ce84630102222409e802101810e76008805d070210dc19e8afe872b0174494859f15b201ea047c38f1256017449480f5011e21842d587d9148e285c4728119925a10dc1c7892b01ea22ec2b081cd0b0215dc08c822f16cd023e0b782650882017449485610022248c0ee88f7111204f431787d90fc2285c3868577098613041fb80210dfe023a1c7c92d01ea3ebc45d4385853e30d2179c2f318f50236046867e823715643108bc5018a05ca07ac11b125632ec07a892c86ef156c38a40f583ba23dc02e892911ca090402e8929010603d208dc1dd11ee017408d892885e3071c67842a5858607445a542a38c9e1ab46af862110c9057e36182990ca60b240af89ad0d3a1c9c5ff8dbf0bce345a138c64f0d5a1324033c64f0d5a019a0eec8e5125a017413289290c5e1f5c0ee86570d6e00444688805016612ea0eec97704020bc20cdc4c10b7631e20cac081201e22220c5c1270c79046602e8929124a066c2b2411591ca20ac02e8929023223dc08a88bb1256046e14382651999045647b805d1252004408a811909f2248c0c58a970235062e47282d91ef6228c02e8929023224ac13282710c42156421b89628233046447281738d522ed208cc2d911c9045647280bb8ba63d42051c133014602ea05fc11502323712008c92d00222344311819311c902be2d58aee80230a94324805d1252004447b82351a8202bc00888f700ba24a40b98907125a065445d80bf12560a1c47286b503ca12ec49388d10b4a))) (q (ReplayFast.packedGroup 6 0x10247da816682430474090868d03de3e8416785b50c46059c7da83fd043b286c886866e83df15640b3c00b00fa23ba090c07d024215640934121823a01f42da8623008208740b385d30d6a1a940908ca7024f002c477412189f2072c2c9853906ce01d4002821f024e048411381f303de186421b833308ee0c2c1bd810700162df4561421d8c46072c4ca81cb0c46087411280a1044e0c340ca891f109213e4937430d8026002a185c1950b2e247a026c621009a1a7a160c43316c618ba08ec11d02ea090410dc2b1164508462e8836a840713cc19d84e4823b0b5408e820302e90476160817505aa18bc10d822704221adc31182cf02ea16248e386110832001410f8897023a28d2160c2c10d720c2c1ea91a311650c2e16086b9097622ca168c257038e2b242fd832485831ae40ba82c1170a0e3c1688897036a22dc2d585a5117e230431085d306150b460ba82c1170a0e3c35c85b10b4e22dc460842900c60f547be42c182ea2e141c782d107aa2d3c16986b902ea176421085fd0bea0c340e381c50aa6225c4ff85b10b4e22dc460862105810e3e16a862d02e90b563ec82b19d5a010210dc1750482089c5c286b70ce20b3c31182110a3627ac090821b043e0c9430881c70c0605aa108c623059e1adc0ba80410bb204a434e83ff081218345b5862b0c5e17f40e38593064e169c46041298bb2150a04dc1d9071d01860e58625044208746878211025215642ae89f7000a261c0fc82d5072e01842e282b480c3094c04d8397189200fc2e682b100c108666438ac681c710dc07142178d520862108c211042d1206329866c88f3121c2774009890e002223bc48709d90efe24383be80bb129402e4471893a0172236c4a100b9036606c805c819f033c02e43bb87760172235c4d500b9119e26c805c88cb137402e40d181a2017206bc0d700b9115e26b805c87730ee402e444d89b6017221ec50f00b910ee285805c886b134c02e441b89a2017220bc4cf00b9104e266805c876f0edc02e43db87b60172200c43500b90df632c805c80e30974038404980920df21f8c057104d0fbe3548640833719240cd43e5859e192a1f0c56108d9063e06e818e87930ca450c406988ea01a2071c45901c50d1e1e483468433193c2ef4217842e0862119c24f1555028e11980a280bf2d0402f43dd809629e21e6cae100ed01963ee806482bf35540af41b58d6e06d2025c6b500950f160e88a8e87871ae42a040158d8a00521d6c62516550e7e129882e873b1adc5b043958c9a16ca1a1c7a50685020e32b80828027174c00940038d52000a1c7d17101810e2684b80768707358c03b43798652282a193cc1d041509061938241048e220a1b9c4a700b90d0e354864f101648e2193c8b5049a21f218dc8c5032a0904480400f801e18fa183c00f18750c0600785b685fb003c29042f7801e1192136c00f20ed09ae00785e884d3003c5814267801e0e0a132c00f243d098e00790ea84c3003c57f4255801e33e211cc00f04d508ae007826c8417003c45541f1801e24ca0f4c00f11fd07760078480836f003c13441ad801e23620d4c00f0d9d06560078946831b003c487418b801e12120c1c00f090505f6007891c82eb003c4614143801e224209fc00f0c4d04e600789408247003c49d411786f2164a084cd0b11cd03862d5834318c1005e0078e6511b20dcc47f4011801e005c00884330a4205cc4a38d79091102ee00788ed00fb038416c81d10cae188c00b807d00a602ec112816704f20a0434b80f7001102ee0be807d83a2005c16c807d0cae04e203ec07d0cae074416c80e10c46087c1298527044a2f6c0c281930176491c05981230a3502ee00786230a4e064c0e882d9043e094c1128165044e03841008017002205cc7a885d9000a042409f800b022e1fbc51d862f21d602ea09fc93d0286250a05dc00f002e00440b98947243e250447f89331af22244331813d0fe204fc3e185b3008901f6007862301c202ec0c98e7b0b6a074416c821f044e089432b8017002205cc140816b018601f42e98603105609e430c8f510be24a6c14184f9248e146c0f88c530046317420d8905152e0e0c24687950f2e1df43f986630ef502ee31181d105b2089432b80bb0c3205ac2ae858d12ce3d4465a83ff0cae20ac5bf85f88177188c0e882d9044a05ac03ec1d105b2195c00b828100fa09e407b8009031602ea070c0e11869048e1ff85f881c3074416c86570502048c07081750c46064c0e882d9044a060c0d686711ea1060e32b862302d6174c7da8f510812491c65a4175801e03dc53086230326030c14181d105b2087c1128657002e05cc1298527030215f415c833d02ea10dc23b8485080105d600b801110f2241433287ef0fd21df43ac84491b02123209cc18d04f1038616c81d10cae0a0431181751ea203840c9867081c3188c0e882d9024605d47a880e10cae001420483ff04f203dc7da8a610271048e16c81d10cae048a0bec2d90cae005c02b823882eb038416c81d10cae05d4091c281002e048a0bac2d903a2188c7bb822481c30b6432b801700aa08e432b80e1248e3d42070c5d300aa195c0e8818b231a188c16c822500a605ac35b80e082e705d435d4143801e173c4a38623043e089c56e4139843e08940b581850bf1044e3118f3881eb093444a40e1801e) (q (ReplayFast.packedGroup 6 0x2f61ed8bd68023004405e812d066e0302111c37d01b211b20d3c1a7035e09da0e2c84d018104a612d8011025205f41ac84e3038a02f42da82430445096e008812902fa0d6427181c50d9a16d466f412986b20b6400886cd017a04a420d8a2f0c9a10c40e2814306de0c7c11382511df605d2111c6cd0bfe337c2a48346825300442da8129044601da094c17305b2096c00880bd0b6a04a40c6836104c90dbe16180c086d7105c21a803e86c31b34210854905960c8c2f6854300ed099609c842f0d9a17fc2fa81c70b9e47dc105412984b6004436680bd0b6a10a410785ff037e04a413285e085b3096c12180bd025304a403b4243848605f416c80c0862f051458342d98022399c26f82d8848702f412d80110d9a090c132c4bb0181090e12d80bd002216d41218175055212d4795826506c21b342a983170bfd0d8636683e31b22298c2fa81bf0bc1090e14180110182399c14c826500de082c0a182d9010e090c2548a72868f0b2c19141e790321834366842916fa17fc0f383a684b716d400886cd04b60d1c00281bf0bfe14cc1acc2d90181096e210825a868f144c03b433b8d9a10842038b751c7d0b6605e85b505b20cde03e807680df1b3419b4009801201ba05ec0bd008201da198c6cd087a0514134432b884210ec2a940bd818202f40ca8d55002109ae8698004817b01dc0608011017a002c2da81930c0e05f425984310c9a2bd43bc8b1e845b08b40a140e5866237d205ec5b502fe02f419580e50d120ccc52a8b49060e314c06040e5865616d40bf80e5018204e41858077008210cc135432b802202f4096819502e607a40ba807700820d840d640bd8b6a05fc19d8d9101ca06340d6801102860cac5f282b7068e02f215bc13906da065428b8b4282630db415b40bd885a10cc2098463010202f430d8174817b029c366818d045a0784395873312ee1c344c980bd186e0aec00e81311442082a195c32b068f050c366868902722cdc19b820a867705fc07280110b6a0d7419d832b031a050c0d68347038e082c03b8041044610cc2378138868f1b3466f85ff0a960c8c17c80c0867705fc1ae80110d9a16d419d8077068e0fb41e1840300090d1e36681c5037e138c01f83d5028e154219dc17f06ba0cae73380c082ff05fc00840e5802203940bfc265025b355406040e584060042061c52f0a5a12c427f401180ee0044096817f0082193411240ad8c461adc30686150ab60f94263816b0159004617e8077008210cc03b80c3025a048c13881950b7605fc02081f1032a12bc09c864d15ea1f343f4879f0f1a1e5c60f881b0022123407283b102b61492061c07700821934096812303e207a4194800f032a12bc17e843315ea1f343f487971796307c246817501820a0c06183b2801f003c551432982fe01dc020864d025a08960f8817d095610c409c82fd1b8648043d186d90efe0db41b7834682ff04b4091855900ee18842da833b194e004c2e985751f6a05fc1fe832a82ff00e42fc817f02b103762ac86210a8a05944ab85750bba0ca44d78fa101ba02b60568224869325741f185c8867704b409180770b6a076400381c99436156431080130ba615d47d881691f6a07241ec85f906570e446ce41bd8ab2175c0b181bd09e217e41bc8574861f0df42ff88210bee06bc13e827901a21854565880685eb0df417a80d101b2156c1958575100e0f8c23842f588da0dcc232844d06560ef474e803f07f6070c18a42c58ab2034e17a880680af00dc344833301a6399c02b82c7058a2c1c0b481b11eb6334418785f480af0ccc0ea85590aea329c01b80571ff60ccc0ea85591d22181487c827b009e10e202bc0570baa05a468e859481a7399c2ac82c30c4a09f4069804f160e38d401f8fb507fa00e2199c55b16310c662ac92a0861b1004780430b82aa29fc08a857c85bf119416f41138ab2194c1a440b38d520d0c059811286130ddc5a441fb886e064401182510ab60bac08781fb0632062c1d2840b06fd05e6212817885c3118c22d82eb14ce062a16fc44d007d0b6636191448563321c33d8679089a257210fc6c3137d087606c828083af0d5c05c412d80ee1584132864f0d5204b40be800f140104b62b08265043a0bf40f88041095610c432686a90c9e16d410f869d03ae05d4096813906b206b416c80c0843f07c402084ab086219343108623027206b40eb835902e9087615881f1008212ac219864d043a158c900421d8ba604e43db8b32825b1aa43278bc502ce174c338812d000a0ffc2fa41d78d52193c2da867b024f0a7c060402d801616d4020802d127a24bc4e08b1b09f623ec254812197922232016c00b0b6a00b4090859f0ac6250c47e888f1f5e2c6c12680df123500b600585b507ba2704093802d0612250a093c041141a27040508f351269048616a862a800f001c32b864f0c1a16d4311811d0242075c09381c98bba07247da41d7800e193c32b81d7024d085e35a897883af04742da80070c1a04847bd86230ba63ed41d68575221a00141948ffb015a0e445068b34839310241fe8f7d043904867d0800705c21a4c34182df059e195c32785b50c4604740938a1b1f52075c7da40078b6a0474090821f059e3e8416f82d9042e1aa41f780070391087e0b3812083df1aac02641678d52180a090c1210c06188c7d085dd14a6) (ReplayFast.packedGroup 6 0x1b5452487d7150607845778b87088e009a047c00f1f1624dc03582430c02287c073890280d703d4481402b80563e2c49b8903001e248449f851d0fb2291c4a2859f16be1f8436a87d71506140c298842b08f604dc3bb848b01e500ae49f8f8b126e003c49089030486180450f806b00da0e0c15788af0056039c463402b8fb227c43008d830fc21b543ef87211492291c6e0840500560fdc0438aef199a1ddc371808e81cf248449f87d913e2360c0738894811f111c047406b91ba003c7c58937048618043eb8a8309ea140448188dd001e24847c58937127e1f644f88d830fc21b5428e806b097e04ec2d780f280d701ac4b640e783b21f8c36e87d913e2197431b82bb01ce08f2121c00f04bd08f61488f1c8467321c74d89a905bd08ae09b852c801b1f64731800c8447194c14f867a83bf45cc0ef42218c9a0b9a065c24b019506ce50f82411a81067e06b843d08d900068ef81551e7a0e7c08092310c1a28940004199853e3cf206ec0dd07d104f600788e2824f10c44e54113990e0f6c5f640dd8772020a046c3db0465022e0ab841481070f6c111407b8c9e059c0d987dd1f42107c11e40358fb223a477188ea805f18845d385dd0115003e03d802f001e01dc017c07b006a00bc4db8aa30b7e29ac0cf8ddc805f00bc01a81270482020c31787d715060234473804111c2206c475408d886e023403d80350106193c09381b301ba090c551408d8b7e01ea041c083006b00d4478405f91ce2f244404035822601ec2df805f005e09043298481011a0d6c5338ddd0c0e184c30a855b0c5e1f643eb8a4912ee141c0a68675045643e413f82bb006a41cc1108a44811b00bc120805f011a04f431787d71506251440d8912827b049c49b408d8ca6044c03d85bf005e090422b8401144e394c1ae808c822700bc463405f91e201ec2df833317ce1a2401b802f0ca6044c72981d50cfe29ac18c819921f2017c66887cf06c901ee09e80c1005e01ec120813d03af010431787d9143e37f20d9c6210c9e1aa43018bc50fa62c22061c137018504f6041807a813304ec2588a8a80f723c421b802f071202643f086d50e1a1f641a38ead00ee049c49b8903005e231c220865d0366225409e81d711ba074403d82bb1e220d320ebc13d014e2d1c1a6407b88ae194c017807b03ae394a03dc4570ca601ec068827a8367115c329802f09f211b4068807b0542394c1ab81b2868f10dc1a34353925e16ac484434d8a5237bc1ac4347868e115c0178077071209b649f89130c9a09b21a3c077005e231c09382410c5e1f6452481e101020cde0c5845e85ef017422d42ad81a20174130426d8b560432119c5591e01049e7c58d55021503fe2008e1708e103de326810c81c7100408080f7012b0174231406b87ea03fa017cfaf005d00f648985ab127d00be017829f11e100ee28a8880805f3ebc04a8a6b08ae12a4017803b00d60bdc01e823308ae12a413688e7120622543c988dc812b00bc01d806b05ee00f40938095055a183c231833d01c6434449f838315dd0cb62cf893e855b00bc01d82f70cfe1b9c15681cb03fa17ac0fc42ad886e117c231834d072629540fe81f904720604278813f17050256017803b190e100403d8463069a0d1a03dc9b30cfd00ee017803d00f600ec17b80950952115c5358233a3a624dc481893f112a22bc27d881e812b025c11988f0807700f459d807b0fc21b5415684a908ae025447384fb0075025603d8095055b1f843868097010208cc47389b30cfe271444a900f11b908ce4d9870080f700bc035c4e1034100ee2b78528805f3ebc01d8a6b08b2115c27084a9007a049c11991d306a618cc3f086d500d60cf48778a8b21de2bbc017406b8076138421b806b03161182035c03b09c21164535823323a610dc22b84a9024e00f41a986330fae2a0c03d893700d613ec2198731055901ee0408127007a0d4c31987e10e1a1b540e58625045e1864323865300f613ec44d852908661c7c017407b921201ec47c426d88b213a453581cd203205441364233824e00f401d84e108ae038e31787d71506225449b80af8a2a2372035c90b103624e201dcfaf00d6194c01e803b0c1e062c22f8261067a0e3447480af11c101ee473889b110204f4119406b8cfe038c03d803b80d600ea104c3bb066d00ee1968ac70075038e10480e2807700ec196c65311e100ee01d867f00f726cc04b818b00f500ee01d85bf0c1a184418380970871068623a820680d72b1c36081cb17ca01ac4d9809703fa43440d042f78b7e00ec3068a6680f70bdc22f832d13e900f67d78076807716fc22c84372292038c03d867f007600f40fa8aac8493221412688f2824f0dec0938579049200ec00b89b313710dee0938881049a237a157c903049622ba124c127002e072c1138b0103f207dc04b803f02a215e2093c1e9002e072c11381430492082c1578127160200fc04b81f8824f00ec09381431366005c0f4824904160abc5358a2701810de61dc8b48855f0abc8e943778b421d6a1b7c57b1d7e07f21b0c34d0c890d6626584110f310c162598a6885db1b0c182902305da1a045438f86868f033c02ec46d1aae0172116c347170a08b40ba4347970a06b219bc43b08e10b6614a829716a9099632782e484b7034402e424583b2091419342438ab220245eb8dbb06ed)))) (q (q (ReplayFast.packedGroup 6 0x400a81cb04a203f402380010d8608cc5dd821f02060f9c23c404780020aa43618d710c85005600086c3002a16fc00f80c1002a000436185bf003e22cc00a8001011e000c122804704e207fc457894508661c2a023c01500021b0c2df801f008e156402f88f0808f00040478003008e0b3c0338aa3015a0d22023c245115e248403c8944803f33740004015803e22cc0448003048a0004177865d11d2226c72b87d91d5629242c140038002000c00a88510155005600a8001000616fc68286c3038e337c76982b1017e0164532895d077e2a8c33d8681016e183c308814d08f24a9c58389f301f22a9c03f40158002000c2df8d050d86071c66f82570596033c18f860d15962572001c0b30006030c0008015004a011a061c003000202cc00a822d018610cc06d815f0b1e099450f80e7024604a40c6817d06ee04e206dc22d04da01da061c0b300823e2a001c0010166005406d8003128a01dc49f89130b3e023c21980db128a0db45ac86688167030c0598059800205ec02c40b38186023c21980010d8608b407080e50c9e057c50f80b301ce0a8c0b382f11611039e34a89588167030c047800101ca057c50f811d0b1e03841168433038e1b0c5328aa512ba039c0598d5f054636fc00240b398161f6405940e7925e246446a8a81111902ce3168ee30166246a072c0c3011e10cc49b84fb0c9a1f343c6925681c3000403b80df82be0302061c001038e095c0708077127e036c4a2859f01be1b0c06182a916de0bfc18882cb1366337a061c0c3143e10cc03b88c718161f6412c862c81c30004361864f06860b3c69183e481bf030c33b404780021b0c1548ac714ee0bfc1888047028a26cc7c386ec80b300040e386c30552097453b82ff0622207408f89b305da00040e386c314ca257402c40db8002095c0e389e5019f000436180cf12ba17149068678819f0004361843e811f321c00086c3011d030e000825705320b0c76d40bf80021b0c2df8cdf23ba36741ef860d246902ae00086c30b7e3b4c0f580aa816f00040e386c314ca257476988210d02036c0d783388167167c46b83c7111d02ae00081c70d860c4c4108d05035e109c4ae90e5074d02a60a282cd064902662fe911f083e0012045c4311526022a047c2b10b8e26cc16f8aae811b0be4191408b8356392a044c01f018101e6218870a80bf0004356864f105900be2318355019d00b6072825a803f0a94000400f88320c9a000c02d0ac2007c0008041001e00bc55189b7020a193402f8479198a046c112405f803e00bc35581c5005900d631787d900be0102016c02d005e07c4091800f02fa07a400f8001023a010403c832901121e84045822d0069022e016802f003e02cc06040358c9a04e4255843115ae1bdc01a92010f860d141ca815b01850226017801f0082003c1804079803e0104016802f03e2003c0be84ab086207a4000811d178a13e44348142806b02241428784805f007c020864d001e241400082411a7100b6096802d0002090400789051aaa287c6058034805b007c085864f0d5600bc0f7402b839a08e47794001800200ac04580c08057007c02080010c9a00ac0f8800f02fa12ac21881ad03d20bf460587cd0a121e843cb80a918ea0ebc2444001811a01e400f802d0c5e089c2bc81cb23be3cf40008c5b0202184c4d986a90922157a046c0790116237c007801f008201e41008905011a023c3ec89f10956112c3f086d503b2073c3f086d50fae2a0c79a8099016e02aa047c01f005a01e40458a1311cd023600780790116238a03dc1cb04a606ea02fc64d046d00b6015801f0c9e01e404592390d5213e474d84a9005a23ec090892e805b00ac03c808b001e007c32786a91d3612a409e890501c2017c479807b11fa00b44fc405f803e193c3548e9b095248e427c805e81170e1400f4079803e193c354801b0056022c46f801f008210c432680791191006e74d829f0446006c4d9408b801e238c007801f0d52193c1a0402b9886007a004c2dd0011009e2cf8930803f01dc478802b004e007c317824103320aba015cb3b003f1f6400f800f0c9a31ac490401f91e200ac047808d128a003c4828f8b126e240c64380270b7e022c12088c70c5e1f643eb87e10fc6292454186d50dba3704298801f017e11ec24583f5079e125205fd23d1c3602fa00fc62f0fae2a0c29887d91492370427c850301be22bc2d3847b08aa1b8c24583f5092a2bb419f801f0e51022e2df81990e020abc45784a908ca11342d38a89011600fa046cc87004e18942ac808d022606ca047c02b004e240c047894511ba26ac3eb8977046a2a0c3ef899b190e16fc09f88f101ce431c48986fd05760f6c079861901eb156c10e40f38c2a33cc0ea40e7928a13e406f88af0b4e2ce457440df8b7e0f6c17a408f920623744d587d9149227c411a80270b7e003c6c8833d011e231c572828311e2037c513408f920a112411888f08057003c490402780ee240c49f8027079a26ac5b888dd00da2512013c00f1f1624dc49f89030056009c4a289210fb2291c3f086d518ea167c5af87d71506431c298815b0455009e2bf808f118e3e2c120800f1242240c49b87e10daa00ac63a87d7150625dc3ec89f1127e24146c1859707521d8401383830b5601b446e8371199a0bcc6634027924224fc3ec89050fc2) (q (ReplayFast.packedGroup 6 0xc12094c0030261000600082b680fb000403e40e9800603a2090c0030aed046e0018c788227000c181410d800611ca085c0010cf90416001872c8207000441b40fd80062c9a075c00301d503e60008eec81e7000415a40ef80061bda073c00319a5039600081a881c3000446d40df8002065206dc0011201033e0008892819b000448f40c38002250a05fc001126902ee0008910816b000415c40a9800224f2046c0011159006e0008003011a22fc49e800b003623ec7f58c0312c9006e0008003011a24f4054800b0036010449c84330df21fbc05580ad028206d435140ad8006043402040ab800224f4685892e815324fc046c0010006006c05580a9008202b44a1808d126102b605680a8815702a400d811d015602b616a8ee2815700040018943001602ac6b488fc815702ac3ec80ad036a1a5431940ad8002000c4a1800b008205044f440ab8002000c4a18041148e0e2c45481b50d2a0432054c08b00163a8400d8944806711d421480330152138c0d1819d0bfa2c1c0a28228811b12bc2e5406d801602aa010c06305ca0e1c10b860d1955006e001801b1006010200dc001129624fc00d81c11225006e0008003011a24dc49f894b118e0e0400d816f00da18bc00587d90fae1f845b28a1712ee1c34143828b1812130401083a9112a29143a48de5057d0236000893f129602b40008003001a0b04209894b016a023405d800b21462d9205ac001001a0b04209893f1296231c4578033016a240a05dc00d08ea10a41d0840108260df406c82f6816f0df40cf40b580163ada059c0d900b902b648985ab0f5502ae5758d0a81531b3401984290639023619783170409021e0a38046806711d48348023160e0d8c6718015837e0012006c001001a08b400a80bb002a01da006c01502fa00340194073800202ea02fc82b018100ce0ba8001000606540f884bd024600442bb87ef0f5a1cbc2b58003097a078422289de802b005445c88e300be02ac1204015800200540198241045a021c49e88bf048a003c34a847d00e5021e0068033048208b400a8087048a0234007c025001d021e00088c5117a0fe445b401580be005445f824711190056000805f048208b41138015048a091c0e3808701521adc53d8283111e224c2cf816c8153000c02f8227048208b400a8245010e25142cf890515f1022e000894a810f10342ae818e80bf00cc02f88b88067000c00a862f0fb2285c0198c0b0aee110c4fe40338002000c019400d801a05f40ba808b010e0004001804108623d8c0ca408b801a01da043c08702850036006808b01522462055c981048902a6000891f178e246a052c00305161cb4077899e81170004001808b008202941a8893c814b003404580a50082047405484b308621a54576888507c2223a054c0010d2a0104218894300f21edc52d40a58006022c0208431014a000400689430b3e000c04580a91be20102054c001023a0c6c0da8244811f1f640018eb8811b000c34a8ebb0c55022e4638003112a24141238efa8113079406040798006302a006c00d03ca030400681e511c6000c02086b50ba6079408e806709662c9c03c80cd045a0224446887f11060814045408980063bf203cc067110212cc2188aed079623a2033c00111dd017e000891f0016246475588a104ce0a1c471898111e900360068076808f0a5c046400d801a011c490822d0006297c139887e808f000c1168d4111710036000800d008e07a40ca817502fa050c0088003010e08fc78f4047848201b400d40338c5e1f648188c0a801b003403b401f86fa035c140400d801a0094019800f838e2b3a006c00d001e006e000894b127e3eac457400d8d9a071c0b2840d04ae0814054858b0361000e0b980018002000c154800d00362064308860d0b7e079c5ef8a2f02ae0dba001c001001a006c00f81db001a006c00f80011032183400184ea803f0034096801b001a00042df81e71032321c362884d0006003c45988e3113622044708431010e16c45d98aed0fb212a452481de8037011c00f8047003623a4023801b00ce017c127888080cf011c00d80031135017e00680471cae1f6410c8433003628da023c001001a1b1402384e10eae0304000800d0d8a011c270875711d2017c00180470002003436284e10eae226c001800f0b5a00044c1860f001a1b142708e570fb2291c52485690ace0cf42da84631a361a0202fc0470002003436284e10eae22ca023c0e1011e00340018001002a09140338047115e017c450406780060054122800d0002246449f805f8c9a10c41328058808f00540018245001a0004110892102be042a00ac11d118d003600a800d003f006c0604015801a000c00d889b00060054006808f0002006c00f82a9154635b446488e711d200ec5db8e56803f0034478801b80021b0c329801a801b007c00680df0001007e03b800d801a000436185bf003e0054047822d0006011c3ae843311361c2c4754047801a000436185bf003e23c2006c00d0002260c329858f11e100360238041002a08b4001800105de1974006893f118e0e0c48289210c5a21743ec8a4901690036116892f114a22f448b8e570b5a0032023c015045a000c0008433008e193c0af8a1f00b2357c15181670ba60b4c28d840912b501660a08958808f00541168003127e22bc1108920802b) (ReplayFast.packedGroup 6 0x2de0008205062e454a019c001006601442cc40b5800200d44788041016a02dc02a85b50392002a05bc8f1008200d401b800b0159015602a862e816b019401a88f10082001c056caeb021101d600081cb0ba618844028251141a150c3068f59025601d42114035806a019a049c7c9019900ee05a809a806b02b424b88f1007602dc10180348077024c4788041007618ba049c001015a024c05b80cb008e05540c8839f1e7a03e42ad80f306be157a065c093015a02dc47880d3019623aa069c001039605540c8839f23be3cf41298c5701e60404345803f1f42070c2ec841f0629032e2d3889a81730db44e680b880af114c02b4093816e024c05640b98426016a056c0ad11e100ee3eb8a83119200ec47340b780de278c47440558fb2285c02a40b180ca0a32052c0b10149005600086cd0396094425a8d7114c218e41ae84df086e118c1f482eb16920ed42bd82cb03ea0c8418f8145002902d600081cb04a235c431c835d14c2299c21281fa805f100420980b50002104c2008147054e025c0178106816b0004530843906661854175813508c615c43b640b1800212d412881cb080235c42098a610c720d741f4837908c5026e0ee802302f2000401182511e5618e4106855b069e0eac1d1809b0ae902960008251039610046b88a610c720d7423582e0808f011c48685b11151026e2f9814a8127000447585a7030e226a043c1a10001020e0328f2101da3c6a03fc32d128901be82c862c80cb076400040559a1630ac2598916805b0df42ac830c80030004116802d00fa026c08e402d80ee231c12c8001805a037c0008130809b188402680c50d3500e62e986b505b610a4032806312f1006e2578916801b298469d803e8003003400d802d035a04dc044804108662d6439c81430002479c0c681b5041500b610d800c8033084400e80188037003403e80c1001a01f40eb400f960e003a006c00d058201da007c6251ec90036006801b0ab2003c478837d005a10f406b803907b602dc1b9841300fd00e606b843d00aa00341be84290072105c21a836b14c20f6c1b9806f0046279c1de406f82a6328c2be403987b602da016cb07005a0f6c01c8413086a0dac53080a50172001201cc02d160e017c1be85590072001405a806f0162034412d80e3034a045a037c37d08da11c4068875280730df42ac84210876021c236868901a200e401f402d960e156421483db012610a4583837d0ab200b401189e716fa00e401f80d104b601bc236402d806e2c1c1be8083000a06f488f8a610b8200b2041c37d08760824041407f886a01fa05cc1b90bee151c2fc40b5960e1564002805f06fa021c05880d104b6045c717860b06ca0a02058c55914c209dc0d383d90372182c05a8278814b1564210843b07b6021c049c03906d5021e1be855908da11c4068807fa01a4b12037c43b0779017e02f8145087a0b1c06b801f025e07540e880b080bf1b34583806f028e017a037c6cd160e016402fca610bea17dc2138a3080b31b3421a8297065609aa00dc07700be01dc00d800f001a080c2208523128a022c463890312260a1c2d281050c5a1f6450b8deb07a6029423f40478b4e169444f401b801e003400d88f10d9a104c200837d016e011c00281bf010e0be45308059036e0c9418f82d91cce152c29d835d01b901661be80470826100416181d100b20d7405c40599cce0f12023c4130802108421d8b7508e229841db833a8037003c209800d11e2071c03786cd1cce0c3c53081470656011a007c077126e006c007808b118e240c25780fc8037003c03f8059001e003400d8559006e100404588c7115e23c44818cbb122616c4780828708d2237202cc00f00b201fe065808a80b3003c006801b0ab21a2420088070116231c48182870f8e16d46c8805911e1003e007893680af14ac1d484b71855003e045807f001e003400d862f0fb2285c47880931a1616d402b4093806e10041be805701a62982007c00f00ff18bc03cc7d9120a01e2007c00d003615643448037100e10dc007862f0fb21f5c50b8977118e23744788e6701de342c2da833303aa024c162804f0576058403f40ef806e32ec069c4670559032e08188c701fa240a00dc0770036017e045862f0fb22414792401b80ee003400d805f128a022c49b88c7120622bc14380cb0b4e04143ef84a9095e266c2008fdd06b62dda02fc01b001a18bc3ef899b128a22bc47885a716d63f741ad837d1b4218542ad875f01b2056414a827e803312bc00c8d0a8037231c31787d91492006c684808a80b303441be846700b9006e00d862f0fae25dc22888948037003447882c303a2006c3178b6b06fa03d41be8a6716fa2984068912680370b0c012818b03c610dc00d857106ba0d5473380d28037118441e8a611c86388c2ba400d803604ec02c80890036037c02f826300b205fc0ba813b0d6a048c0068139029a082c07785a1031a10a423a8cb107aa15342548c1a81df006c02c817f008203bc091405f8036016409e805f027104f600d805902fe04ec0208123029a082c0da813d031a06b40a180a7086604a20a6c0410b4603ba09ec6b5073a0b3c30882d10bb20572077c4331b9e03ba09dc01b00b204de02081f101be12bc0088a1108660102098c26303d205d40088c031bd5016600d80768007000c02c412d8006))) (q (q (ReplayFast.packedGroup 6 0x298400e4039844e004c07680d3020e03bc6b68119015e3a9c302906d02bd00be00a8003002602c41b4402d8026034c31280f90232043c1598a32802b03dc01789030c5a1f640168921002a000c0098905112a1f8438685590fc61b743eb8a830072103c46e802924ae029c137849a805b00bc001802d002900e61be8038805b004c016801301da02c434480b70472047401f809701dd00be00a80030c5a1f6401789210ab2103c49b809d00a500be00a8003006e00ba00ac62d011e0052014c01301da04cc15e80a305f60a0c0408160803b0df40a881671582017200ac9210c5a1f5c4bb8003002602c400a8895115e479c46e40158402004c00180b1002a18b43ef899b0ece251444a88af120626f400e89370406244c1b6811100b5007631687df133626f40cd8045003a0db407481110051011605c8503008a03aa05cc7e10daa28ec0738b8e8163031c0b5821514c2025c09040158c5a023c00a40af8026034c174810e80770f4405840158006004c083862d0fae2a0c3ef8767124222540528015003224dc10180b9128900663eb8a83015d00560098003020e24840528895002a00ec45789370032244a052c401014a04fc01581150296033606684628033007431687e10e1a1b543ef899b0fb2285c07480191289025606c81168007025406780130006046c0a2813503ca01f405f80e1136a3f9a0a2c003012a004c415808a80070254067811b0006036c12680f68007046c04a801301a604d403e82c90d6e01d40ad8433000504d604a808a82370254020808a812b05bc020811b00260794415800b00fa02547f3401f858e007a050c37d022d02563ec8a1707e602aa037c40106fa02840378f01028a11ac08e406f88020df403781530aba036404a400581b2058c104800481fb12e4144810480f70d8c17c407181ae06c41ba80d880a3004c06980ed026a071c028807b00e20be436680fd04f902e645788950172244a0b9c0350025046e0b7804102e6002c009807d002e3f9c08d87d90fae12dc25c8a471506159c44689390426273495d4173802600d40b7c00b170e24fa07eccef01f903ae0758028819b11ac2338121019a00fa015c0ed06fa100430c4001805600020b6ce89000105ae185800082cf157c00041659e7a00020b0c3070001057e8fc8000822b0454000415d869600020adc2ff00010566103800082af161c000407180e200020aac1bb0001035606a800082a708bc000410f821e00020a8c2ab0001053e1068000829b065c000414b85d60002048c091000105160a78000827b0e7c000413b88720002028c051000104de50d8000826b07b400041318e0a0002097c49f000104ae8ef8000824740bc0004121a032000208fc1f700010476629800082331ffc0004117a2460002084cd710001041e53a80008207300400041018f6a000207ec79d000103e61288000812f025c00040f592d20002079c1fd000103be0fc800081db073400040e38536000206ec29d0001034e1498000819b055c00040cb82a20002063c155000102b612e80008143094c000409b9142169c48d404b914a169c4984049815a18ba01ac2750001008600081c70526283c16486b720f5004e000802111e2004c2bc8017006a05548ef80f9009200048ef8f3d02023a9c079815501f2157c069835e80930c240004035806a004c01080db049a033a01ac00b0042004c032803516ae092201ac0010042004c47880170af228e44fc80628063246c2cf8918802700044788021009235b4025803511e201240108d6d044e000401886b70a6e019c009816a80cf026c01b803a806b00044788049004235b40258021009223c46b68067006a000402084af141a028409081190fdd02b63ec8a170241012602488f107ba000203dc5d5083a17e203ac0e10476033a033c08d049e033a032c88d049a23ea031c88f049a23f2026c945178e24fa024c021110208ec4644035914a093c445402180ce00d4478804100c6001c0638001006a018c47880070ba618847da80b700ea15640108689007e025c03286b509c60134307845f08c60f241aa8511009201ec8c8406591e202b4020400780ca00042da80071436072435a85a8816b22bc2d8891280a71b3431787d71506014a03ac03500c6008400988f080a7004c05b836b0169004e00080cb0ab2188435b801300ea014a05ac0b503060cc45628a61028e154427c890524ad032e000855903a5014e0b4805307e20cd41eb402f80021a2405b803f012e10dc0178467066d01be000862517d9018e010806300dd02f647985ab11f502d600081cb04a212d412a843d087621d2031c8e10b5623a200dc4b3003500e605e80008043000401a80b50852008447885d30d6a0b6c01c8063041e17f451c83d5042e06742ce82e3023e27fc13440c78c5e1f6450b897d185502de0008559221901862098086806700040b2825300c1008605a8429006a1b3401985d3004102760008559221a2df401f8435019500ce0008035016a1b3401984290c5e1f644f88a17016e027401189e7018e16d461584a912fa032e0008559221a2df401f81470d9a00cc198832b160e00140df8ce0818f00042ac910d16fa00fc795820d028e1b340198ac51b22329c19e81f3018e041c254836b0866112449040b7806a02d400587c7050602dc44d8fab11d1) (ReplayFast.packedGroup 6 0x9344da862e800b004c004882b0007022c000c00d001600140048013001e35b4000804103ca001c02a40018002000c00280b480030024009800110560052000c00b001202dc2ac8b7d007e004c08e800f001a001400082390c0a04bc0a740158016002405b855916fa00fc009811d000a008c00a80170d9a10a40a389e721a6002c00480b70ab22df401f8013023a003c002804f02d209f468782f8802f00140078d6d001a00240058055003618bc2da87d9124236444f88e0a802b002c00480b70ab22df401f800d000a008c009837d005a03440ee807b01e9003e0018005002601f405a800b0012004c05b855916fa003c08e803f05ae0322006c01301da00240058003000a00dc21b8e130169002e002800900260034020882b03ca002a006c0050706000a005c57900060124257892f0b5a2292002c005001215640638815002604dc2e0812101f602c490a80ed024603742da810702ae002c021811704fa18141be80c50b260a3c02a400b802600140048137018e17040908559102a04041a78090800b00240018013000a010441581e5001601f400b8055001a01b41a9400d80260024002882b00fa005c00586210cae03b421b861902a601243e384a90506056423180ef01e60e4c0c08492800b000c01e800d00120014019807916750036009800902e200144c0800d09661d34024400d802602b4002837d0026034c076816d01dd0016001800d000a005405e8019049a012200cc003111a16ac4424015800a00340048033002e0122002c005000600f425784a9010e24da002c00d0012004c037801700920034009800900de005c005840106fa110400184a9002a00943e3828301e2028406b80d10032148c23f83c1007e070c00280d480330024009800d00de0df4076818b01fe19c40924015801a005c2008009002603b403080e50f8e0a0c05080d7160e005422f80ef01e6118c1cd81890bf9005620080090026054c04b802b002a032c01f80d907720d8200ac0090026035c58380ed023e01c42c881850131003602880098006002406185a70b4a023400f80ba8013004c00a86570082000c006807d003a002404d800109662cec1418c1880130034001801d0026005403e8d6d008e010400480ed0032080c0b0804b0c5e0a0c2578c18803b05cc00a400d802a010400684b308620024009810700fa005c076801d13961fbc0408030803f005400480130162031c32b8028801b004c00a80090162031c076845d001a03cc90a8398802b0054045401d8efa28ec78d8b3b010204aa00ac0150042000a00ac01f002a002400980ed003a009c22e8431096600bc00b8b3b13961f640408a17006320340b0402f803a0054013845d096610c4004801f0256020403589ca804f007400480c7003e004c0768151001a005c0798081004e049c00a8920804f007400a84b31241007600480c7002a004c00e8027005e0f6c0188417023a048475f814c8063031c00980ed006203cc90a80a08063004c1be80c7023a03742e0881502ce156c059402f80120054009837d018e00a6076800d23d203ca006c01301c60374006401d802604f409586130ab6485400e4027802a0024063801f002603b459d87d913e2285c4908027183e0a0c07981770299009e00a810a8043113c4a2401f802a000c0048013020e011c014801f013612cc218803905de18bc4e587d9112a02144f88a171c12307c01d8c2a803f004c06980ed003e00bc5308021004d00be0a380588053002400a80030026041c04d804700720bbc025862f097a1f644f88a17185616d401080291c120f4404140298026034c013c37d012900862ad8cf2802b00540048003002602c42bc804706b618bc00c8b6b0802033200cc0970296298409d40158012000c0098107008e080c0258067014a35b43178019112900260018027001200c40108029002a010425980488043000c34a8141002600540da8020804f000c054859f0185002600480030d2a050400980ed002a010432b807d0016009c0c986b5085211d404f8cb1023a0f540a4855505ba44fc13d402780062cec3ec8a171a16009c0554029800601942cf8062802b01fc001400980061a540a0801301da04c40568437021201a4010808b00060504009869501da02b40848131086e01a4010804c8007004c00a80410006188401480cf005e036c126862d0fae2a0c03e80e10a2a064c05f40038052000c009801500fa01d404980408007000c009802f0162002408e835d0052030c00a807d01c2023401180cf008210cc0538b371c5202ec1b38dfe805300bc009801500fa005c02286570082000c076862d0fb21f843f189f1142e1c3436e805302c2020490a8f1b0206221c47a88cf174e03f401483eb00ad014e00a802f008a004c03e80170c5a1f6450b80030506047406e80530d6a064c213860716fa060c610855680a70054020801b021901160178013002a01f40018009023a170402284df0326181c0ae40458006004c08e835d0506005c02281050c26052c5b640098026000c00a807d0cae01040768161012e014c004811680a7195c0768278808b000c0098283023a04141ae8b7d095210dc130402f802600d400ac015011500b602f8012802b000c00980ed002a089c017804502aa35b40168578808b00bc00a8003007201aa00ec16501ba)) (q (ReplayFast.packedGroup 2 0x304005800f000e064c32b80ed0d6a00142148475013e047460a83d50292155416e913f0501003e0018001000e0044020811303e100360008073000d001600380350009002e094818c801305f4008812c800f000403b400580020302001c0df00030004009800300fa038400481e5017e001402080cf01b6) (ReplayFast.packedGroup 1 0x1000e000c044800e8007001c00280030002002402040058002001c02084330272050c00681ad014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2452929 : (runProg 6 (evenMask 217) (s2452929,get4 s2452929 0) p2452929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h43 h44 h53 h58 h59 h63 h64 h76 h107 h116 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2452929 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1322,(R u71 Z1994 71),(R u57 Z2924 57)⟩,⟨⟨Z421,(R (R Z4018 u29 29) u76 76),Z421,Z421⟩,(R Z1480 u85 85),(R (R Z2272 u76 76) u107 107),(R Z3210 u122 122)⟩,⟨⟨(R u70 Z676 70),Z4100,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1614,(R u43 Z2387 43),Z3417⟩,⟨Z979,Z1799,(R (R Z2615 u49 49) u59 59),Z3713⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z3944 u76 76),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1372,(R u120 Z2045 120),(R u121 Z3036 121)⟩,⟨⟨Z474,Z4037,Z474,Z474⟩,Z1516,Z2325,Z3261⟩,⟨⟨(R u71 Z721 71),(R Z4122 u63 63),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1636,(R Z2434 u107 107),Z3512⟩,⟨(R u70 Z1102 70),(R Z1846 u116 116),Z2650,Z3759⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3980 u76 76),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1388,Z2117,(R Z3101 u122 122)⟩,⟨⟨(R Z553 u44 44),Z4057,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R (R Z1560 u23 23) u29 29) u63 63),Z2343,(R u120 Z3304 120)⟩,⟨⟨Z768,Z4155,Z768,Z768⟩,Z1705,Z2472,Z3579⟩,⟨Z1200,Z1905,(R u120 Z2791 120),Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3998,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1416,(R Z2167 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z635 6),(R Z4078 u29 29),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1579,Z2367,Z3351⟩,⟨Z929,Z1742,Z2541,Z3642⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u70 Z1947 70),(R Z2858 u117 117),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1347 u19 19) u59 59),(R u71 Z2002 71),(R u121 Z2937 121)⟩,⟨⟨Z440,(R Z4023 u76 76),Z440,Z440⟩,Z1497,Z2297,Z3244⟩,⟨⟨Z686,Z4105,Z686,Z686⟩,Z1619,(R Z2406 u63 63),Z3434⟩,⟨Z988,(R Z1821 u44 44),(R (R (R Z2620 u19 19) u49 49) u59 59),Z3719⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3952 u29 29),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1376,(R u120 Z2054 120),Z3052⟩,⟨⟨(R u43 Z493 43),Z4042,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1520,Z2329,(R u120 Z3292 120)⟩,⟨⟨(R u71 Z729 71),Z4137,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1670 65),(R (R Z2458 u44 44) u64 64),Z3546⟩,⟨(R u71 Z1146 71),(R Z1850 u116 116),Z2657,Z3775⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3984,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1392,(R (R Z2138 u44 44) u58 58),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z609,(R Z4063 u29 29),Z609,Z609⟩,Z1564,Z2351,(R u120 Z3308 120)⟩,⟨⟨(R Z786 u76 76),(R Z4166 u63 63),(R Z786 u76 76),(R Z786 u76 76)⟩,(R (R Z1718 u2 2) u33 33),Z2476,Z3606⟩,⟨Z1210,(R u6 Z1918 6),Z2796,Z3833⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4002,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1425 u76 76),(R u43 Z2188 43),(R Z3183 u58 58)⟩,⟨⟨(R u6 Z647 6),(R Z4083 u29 29),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1584,Z2372,Z3375⟩,⟨(R Z945 u81 81),(R u43 Z1751 43),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3658⟩,⟨Z1300,Z1952,(R u120 Z2893 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3924,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1354,Z2011,(R u121 Z2941 121)⟩,⟨⟨Z453,(R Z4029 u76 76),Z453,Z453⟩,(R (R Z1506 u22 22) u29 29),Z2303,Z3251⟩,⟨⟨(R u7 Z695 7),Z4111,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1623,Z2416,Z3441⟩,⟨(R Z1000 u116 116),Z1826,Z2640,Z3733⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3962,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1380,(R u57 Z2070 57),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z4048,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,Z1526,Z2333,Z3296⟩,⟨⟨Z739,Z4141,Z739,Z739⟩,(R u65 Z1679 65),Z2462,Z3568⟩,⟨(R Z1158 u85 85),(R u53 Z1866 53),Z2667,Z3782⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3988 u29 29),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1402,Z2147,(R u121 Z3137 121)⟩,⟨⟨Z616,Z4068,Z616,Z616⟩,Z1569,Z2358,Z3320⟩,⟨Z882,Z1724,Z2484,Z3614⟩,⟨(R u121 Z1255 121),(R u6 Z1924 6),(R u53 Z2818 53),Z3840⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4010,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1457,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3198⟩,⟨⟨(R u6 Z653 6),(R (R Z4089 u29 29) u63 63),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1589,Z2378,Z3382⟩,⟨Z970,(R (R Z1769 u3 3) u33 33),Z2577,Z3690⟩,⟨Z1307,(R u7 Z1967 7),(R u120 Z2900 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3936,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1365,(R Z2035 u56 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z468 u76 76),Z4033,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1511,Z2312,Z3257⟩,⟨⟨(R u7 Z706 7),Z4116,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1628,(R Z2429 u107 107),Z3472⟩,⟨(R u70 Z1095 70),Z1834,(R Z2644 u116 116),Z3746⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3974,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1384,(R u121 Z2100 121),Z3088⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,Z1533,Z2339,Z3300⟩,⟨⟨Z751,Z4147,Z751,Z751⟩,(R u65 Z1685 65),Z2466,Z3574⟩,⟨(R u120 Z1193 120),Z1883,(R u53 Z2759 53),Z3787⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3992,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1408,Z2161,(R u121 Z3150 121)⟩,⟨⟨Z625,Z4074,Z625,Z625⟩,Z1573,Z2362,Z3335⟩,⟨(R Z892 u81 81),Z1731,(R u121 Z2516 121),Z3620⟩,⟨Z1269,(R u70 Z1940 70),(R u120 Z2840 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z409 65),(R Z4014 u63 63),(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1476 u85 85),Z2263,(R Z3205 u122 122)⟩,⟨⟨(R u70 Z668 70),Z4094,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1609 u64 64),Z2382,Z3388⟩,⟨(R (R Z975 u18 18) u19 19),Z1784,(R (R Z2591 u116 116) u122 122),Z3707⟩,⟨(R Z1318 u122 122),(R u7 Z1978 7),(R u120 (R Z2908 u116 116) 120),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),(R u71 Z1997 71),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z433,(R Z4019 u76 76),Z433,Z433⟩,Z1481,(R (R Z2273 u76 76) u107 107),Z3241⟩,⟨⟨(R u70 Z677 70),(R Z4101 u63 63),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1615,(R u43 Z2389 43),Z3424⟩,⟨Z980,Z1800,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3715⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3946,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1373,Z2048,(R u121 Z3038 121)⟩,⟨⟨Z480,Z4039,Z480,Z480⟩,Z1517,Z2326,Z3262⟩,⟨⟨(R u71 Z723 71),Z4132,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1637,Z2435,Z3514⟩,⟨(R u70 Z1103 70),Z1847,Z2651,Z3760⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3981,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1389,Z2124,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z580,Z4060,Z580,Z580⟩,Z1561,Z2345,(R u120 Z3305 120)⟩,⟨⟨Z769,Z4156,Z769,Z769⟩,Z1707,Z2473,Z3598⟩,⟨(R u120 Z1202 120),(R u6 Z1909 6),(R u120 Z2792 120),Z3806⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3999,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1419,(R Z2168 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z4079 u29 29),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1581,Z2368,Z3353⟩,⟨Z931,Z1743,Z2553,Z3652⟩,⟨(R (R Z1295 u18 18) u58 58),(R u70 Z1949 70),(R u120 Z2887 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3916,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1349,(R u71 Z2003 71),(R u121 Z2938 121)⟩,⟨⟨(R (R Z442 u2 2) u9 9),(R Z4024 u76 76),(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1500,Z2298,Z3245⟩,⟨⟨(R u7 Z688 7),Z4106,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1620,Z2410,Z3436⟩,⟨Z994,(R Z1823 u44 44),Z2632,Z3721⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3954,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1377,Z2059,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z4045,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1522,Z2330,Z3293⟩,⟨⟨(R u71 Z730 71),Z4138,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1673 65),(R Z2459 u64 64),Z3563⟩,⟨(R u71 Z1153 71),(R Z1851 u116 116),Z2661,Z3776⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3985,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1393,(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z610,Z4064,Z610,Z610⟩,Z1565,Z2354,Z3309⟩,⟨⟨(R Z787 u76 76),(R Z4167 u63 63),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1720,Z2479,Z3610⟩,⟨(R u121 Z1246 121),(R u6 Z1920 6),Z2797,Z3835⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4003,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1426 u76 76),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z648 6),(R Z4084 u29 29),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1585,Z2374,Z3376⟩,⟨(R Z947 u81 81),Z1752,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3660⟩,⟨Z1301,Z1958,(R u120 Z2894 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3926,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1356,Z2016,(R u121 Z2942 121)⟩,⟨⟨Z454,(R Z4030 u76 76),Z454,Z454⟩,Z1508,Z2304,Z3252⟩,⟨⟨(R u7 Z700 7),(R Z4112 u63 63),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1624,Z2418,Z3443⟩,⟨(R Z1001 u116 116),Z1827,(R Z2641 u116 116),Z3735⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3964,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1381,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z525 u76 76) u107 107),(R Z4049 u29 29),(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,Z1528,Z2335,Z3297⟩,⟨⟨Z745,Z4144,Z745,Z745⟩,(R u65 Z1681 65),Z2463,Z3569⟩,⟨Z1163,(R (R Z1874 u5 5) u33 33),(R u53 (R Z2721 u49 49) 53),Z3783⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3989,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1403,Z2154,(R u121 Z3138 121)⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,Z1570,Z2359,Z3328⟩,⟨Z884,Z1725,Z2485,Z3615⟩,⟨(R u121 Z1258 121),(R u6 Z1925 6),(R u120 Z2837 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4011,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1460,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3199⟩,⟨⟨(R u70 Z661 70),Z4090,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1590,Z2379,Z3384⟩,⟨(R (R Z972 u18 18) u19 19),Z1773,Z2586,Z3691⟩,⟨Z1309,(R u7 Z1973 7),(R u120 Z2901 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3938 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1369,Z2038,(R u121 Z3026 121)⟩,⟨⟨(R Z469 u76 76),(R Z4034 u29 29),(R Z469 u76 76),(R Z469 u76 76)⟩,Z1512,Z2317,Z3258⟩,⟨⟨(R u71 Z714 71),Z4117,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1630,(R Z2430 u107 107),Z3508⟩,⟨(R u70 Z1097 70),Z1836,(R Z2645 u116 116),Z3756⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3976,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1385,(R u121 Z2107 121),Z3097⟩,⟨⟨(R Z550 u44 44),Z4054,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1534,Z2340,(R u120 Z3301 120)⟩,⟨⟨Z755,Z4150,Z755,Z755⟩,Z1687,Z2468,Z3575⟩,⟨Z1194,Z1889,(R u53 Z2761 53),Z3789⟩⟩,⟨⟨⟨Z315,Z3993,Z315,Z315⟩,Z1410,(R Z2164 u122 122),(R Z3155 u117 117)⟩,⟨⟨(R Z627 u69 69),Z4075,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1575,Z2363,Z3337⟩,⟨(R Z894 u81 81),Z1733,(R u121 Z2522 121),Z3632⟩,⟨(R (R Z1290 u18 18) u25 25),(R u70 Z1941 70),(R u120 Z2841 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4015 u76 76),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1477,Z2266,(R Z3206 u122 122)⟩,⟨⟨(R u70 Z670 70),Z4095,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1610 u64 64),(R u43 Z2383 43),Z3390⟩,⟨(R Z976 u19 19),(R Z1794 u107 107),(R Z2592 u122 122),Z3708⟩,⟨(R Z1319 u122 122),(R u71 Z1988 71),(R u120 Z2909 120),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z1999 71),(R u121 Z2935 121)⟩,⟨⟨Z434,(R Z4020 u76 76),Z434,Z434⟩,Z1493,(R (R Z2274 u76 76) u107 107),Z3242⟩,⟨⟨(R u70 Z679 70),Z4102,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1616,(R u43 Z2393 43),Z3432⟩,⟨Z982,Z1803,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3716⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3948,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1374,(R u120 Z2049 120),(R u121 Z3040 121)⟩,⟨⟨(R u43 Z481 43),Z4040,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1518,Z2327,Z3263⟩,⟨⟨(R u71 Z726 71),Z4133,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1638,(R (R Z2456 u44 44) u64 64),Z3515⟩,⟨(R u71 Z1142 71),(R Z1848 u116 116),Z2655,Z3762⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3982,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1390,Z2126,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4061,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1562,Z2346,Z3306⟩,⟨⟨Z775,(R Z4157 u63 63),Z775,Z775⟩,Z1710,Z2474,Z3602⟩,⟨(R u120 Z1204 120),(R u6 Z1912 6),(R u120 Z2793 120),Z3823⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4000,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1422 u76 76),(R Z2169 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z641 6),(R Z4081 u29 29),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1582,Z2369,Z3372⟩,⟨Z933,Z1744,(R (R Z2562 u49 49) u58 58),Z3653⟩,⟨Z1296,(R u70 Z1950 70),(R u120 Z2888 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3918,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1350,(R u71 Z2004 71),(R u121 Z2939 121)⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R Z4025 u76 76),(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R (R Z1502 u22 22) u29 29),Z2299,Z3246⟩,⟨⟨(R u7 Z691 7),Z4107,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1621,Z2411,Z3437⟩,⟨Z998,(R Z1824 u44 44),Z2633,Z3722⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3956,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1378,Z2064,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,Z1523,Z2331,Z3294⟩,⟨⟨(R u71 Z732 71),(R Z4139 u63 63),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1675 65),(R (R Z2460 u44 44) u64 64),Z3564⟩,⟨(R u71 Z1155 71),Z1852,Z2662,Z3778⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3986,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1394,(R (R Z2141 u44 44) u58 58),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,Z1566,Z2356,(R u120 Z3310 120)⟩,⟨(R Z790 u76 76),Z1721,Z2482,Z3611⟩,⟨(R u121 Z1249 121),(R u6 Z1921 6),(R Z2804 u117 117),Z3837⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4004,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1427 u76 76),(R (R u43 Z2192 43) u44 44),Z3192⟩,⟨⟨(R u6 Z650 6),(R Z4087 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1586,Z2376,Z3378⟩,⟨(R Z950 u81 81),(R u43 Z1754 43),Z2573,Z3661⟩,⟨Z1303,(R u7 Z1962 7),(R u120 Z2895 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3928,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1359,Z2022,(R u121 Z2943 121)⟩,⟨⟨Z457,(R (R Z4031 u63 63) u76 76),Z457,Z457⟩,Z1509,Z2305,Z3254⟩,⟨⟨(R u7 Z703 7),Z4114,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1625,Z2422,Z3445⟩,⟨(R Z1002 u116 116),Z1830,(R Z2642 u116 116),Z3737⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3966,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1382,(R u121 Z2096 121),Z3084⟩,⟨⟨(R Z526 u107 107),Z4050,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1531,Z2336,(R u120 Z3298 120)⟩,⟨⟨Z746,Z4145,Z746,Z746⟩,(R u65 Z1682 65),Z2464,Z3570⟩,⟨(R (R (R Z1186 u22 22) u23 23) u56 56),Z1879,Z2753,Z3784⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3990,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1405,Z2156,(R u121 Z3143 121)⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,Z1571,Z2360,Z3331⟩,⟨Z886,Z1727,Z2486,Z3616⟩,⟨(R u121 Z1261 121),(R u70 Z1935 70),(R u120 Z2838 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4012,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1466,Z2260,Z3200⟩,⟨⟨(R u70 Z664 70),Z4091,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1595,Z2380,Z3385⟩,⟨(R (R Z973 u18 18) u19 19),Z1775,(R (R Z2588 u116 116) u122 122),Z3692⟩,⟨Z1312,(R u7 Z1976 7),(R u120 (R Z2906 u116 116) 120),Z3879⟩⟩⟩,⟨⟨⟨⟨Z161,Z3941,Z161,Z161⟩,Z1370,(R u120 Z2040 120),(R u121 Z3027 121)⟩,⟨⟨(R Z471 u76 76),Z4035,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1513,Z2323,Z3259⟩,⟨⟨(R u71 Z717 71),Z4120,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1634,(R Z2431 u107 107),Z3509⟩,⟨(R u70 Z1099 70),Z1840,Z2646,Z3757⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3978 u63 63),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1386,(R u121 Z2109 121),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R Z551 u44 44),Z4055,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1540,Z2341,Z3302⟩,⟨⟨Z758,Z4151,Z758,Z758⟩,Z1693,Z2469,Z3577⟩,⟨(R u120 Z1196 120),(R (R Z1901 u69 69) u117 117),Z2770,Z3791⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3994,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1412,Z2165,Z3158⟩,⟨⟨(R Z628 u69 69),(R Z4076 u63 63),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1576,Z2365,Z3339⟩,⟨(R Z895 u81 81),Z1736,(R u121 Z2528 121),Z3633⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u70 Z1944 70),Z2849,Z3861⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z4016 u76 76),(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1478 u85 85),(R Z2270 u107 107),(R Z3207 u122 122)⟩,⟨⟨(R u70 Z673 70),Z4096,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1612 u64 64),Z2384,Z3413⟩,⟨(R Z977 u18 18),(R Z1796 u107 107),(R (R Z2593 u116 116) u122 122),Z3710⟩,⟨(R Z1320 u122 122),(R u71 Z1991 71),(R u120 (R Z2910 u116 116) 120),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z3912 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),(R u71 Z2000 71),(R u121 Z2936 121)⟩,⟨⟨Z437,(R Z4021 u76 76),Z437,Z437⟩,Z1494,Z2276,Z3243⟩,⟨⟨Z682,Z4104,Z682,Z682⟩,Z1618,(R u43 Z2395 43),Z3433⟩,⟨Z985,(R Z1820 u44 44),(R (R Z2619 u19 19) u59 59),Z3718⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3950,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1375,(R u120 Z2051 120),(R Z3050 u107 107)⟩,⟨⟨(R u43 Z484 43),Z4041,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1519,Z2328,Z3291⟩,⟨⟨(R u71 Z727 71),Z4134,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1639,(R Z2457 u44 44),Z3545⟩,⟨(R u71 Z1144 71),(R Z1849 u116 116),Z2656,Z3763⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3983,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1391,Z2135,Z3105⟩,⟨⟨Z607,(R Z4062 u63 63),Z607,Z607⟩,Z1563,Z2348,(R u120 Z3307 120)⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,(R (R Z1716 u2 2) u33 33),Z2475,Z3603⟩,⟨(R u120 Z1207 120),(R u6 Z1915 6),(R u120 Z2794 120),Z3830⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4001,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1424 u76 76),(R u43 Z2185 43),(R Z3182 u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4082 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1583,Z2371,Z3373⟩,⟨Z942,Z1746,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3656⟩,⟨Z1297,(R u70 Z1951 70),(R u120 Z2889 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3922,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1353,Z2005,(R u121 Z2940 121)⟩,⟨⟨(R (R Z446 u2 2) u9 9),(R Z4026 u76 76),(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,(R (R Z1505 u22 22) u29 29),Z2300,Z3247⟩,⟨⟨(R u7 Z694 7),Z4110,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1622,Z2412,Z3439⟩,⟨(R Z999 u116 116),(R Z1825 u44 44),Z2639,Z3724⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3958,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1379,(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z522 u76 76) u107 107),(R Z4047 u63 63),(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1525,Z2332,(R u120 Z3295 120)⟩,⟨⟨Z735,Z4140,Z735,Z735⟩,(R u65 Z1676 65),(R (R Z2461 u44 44) u64 64),Z3566⟩,⟨(R u71 Z1156 71),(R u53 Z1860 53),Z2663,Z3780⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3987 u29 29),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1395,(R (R Z2143 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z613,Z4066,Z613,Z613⟩,Z1567,Z2357,Z3313⟩,⟨(R Z791 u76 76),Z1722,Z2483,Z3613⟩,⟨(R u121 Z1252 121),(R u6 Z1923 6),Z2806,Z3839⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4009,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1455,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3193⟩,⟨⟨(R u6 Z651 6),(R Z4088 u29 29),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1587,Z2377,Z3380⟩,⟨Z951,(R u43 Z1763 43),Z2574,Z3689⟩,⟨Z1306,(R u7 Z1965 7),(R u120 Z2899 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3934,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1360,(R Z2034 u56 56),(R u121 Z2944 121)⟩,⟨⟨Z466,Z4032,Z466,Z466⟩,Z1510,Z2306,Z3256⟩,⟨⟨(R u7 Z704 7),Z4115,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1627,Z2424,Z3446⟩,⟨(R Z1003 u116 116),Z1832,(R Z2643 u116 116),Z3739⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3968,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1383,(R u121 Z2098 121),Z3085⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1532,Z2337,(R u120 Z3299 120)⟩,⟨⟨Z749,(R Z4146 u63 63),Z749,Z749⟩,(R u65 Z1684 65),Z2465,Z3572⟩,⟨(R (R (R Z1187 u22 22) u23 23) u56 56),Z1880,(R u53 Z2758 53),Z3786⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3991,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1406,Z2158,(R u121 Z3144 121)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1572,Z2361,Z3333⟩,⟨Z889,Z1730,Z2487,Z3619⟩,⟨(R Z1263 u81 81),(R u70 Z1938 70),(R u120 Z2839 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z4013 u63 63),(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1475 u85 85),Z2261,Z3204⟩,⟨⟨(R u70 Z667 70),Z4093,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1601,Z2381,Z3386⟩,⟨(R (R Z974 u18 18) u19 19),Z1778,(R (R Z2589 u116 116) u122 122),Z3696⟩,⟨(R Z1317 u122 122),(R u7 Z1977 7),(R u120 (R Z2907 u116 116) 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3942,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1371,(R u120 Z2043 120),(R u121 Z3029 121)⟩,⟨⟨(R Z473 u76 76),Z4036,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1514,Z2324,Z3260⟩,⟨⟨(R u71 Z720 71),Z4121,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1635,(R Z2433 u107 107),Z3510⟩,⟨(R u70 Z1100 70),Z1843,Z2649,Z3758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3979 u76 76),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1387,(R Z2112 u107 107),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R Z552 u44 44),Z4056,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R (R Z1558 u23 23) u29 29) u63 63),Z2342,Z3303⟩,⟨⟨Z760,(R Z4152 u63 63),Z760,Z760⟩,Z1704,Z2470,Z3578⟩,⟨(R u120 Z1198 120),(R (R Z1902 u69 69) u117 117),(R u120 Z2790 120),Z3792⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3997,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1414,(R Z2166 u122 122),Z3178⟩,⟨⟨Z633,(R Z4077 u29 29),Z633,Z633⟩,Z1578,Z2366,Z3341⟩,⟨(R Z896 u81 81),Z1741,(R (R Z2537 u81 81) u117 117),Z3635⟩,⟨(R (R Z1292 u25 25) u58 58),(R u70 Z1946 70),Z2850,Z3862⟩⟩,⟨⟨⟨Z417,(R Z4017 u76 76),Z417,Z417⟩,(R Z1479 u85 85),(R (R Z2271 u76 76) u107 107),(R Z3209 u122 122)⟩,⟨⟨(R u70 Z674 70),Z4099,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1613 u64 64),Z2386,Z3415⟩,⟨Z978,(R Z1798 u107 107),Z2594,Z3712⟩,⟨(R Z1321 u122 122),(R u71 Z1993 71),(R u120 (R Z2911 u116 116) 120),(R Z3904 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2452929 ok2452929)
