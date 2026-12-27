import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16913465572) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 138550679928886) (lf 125905424130211) (lf 125905424130211)) (lf 864795044787617948) (lf 6510288921)) (node (node (lf 1302663) (lf 3260685) (lf 1302663) (lf 1302663)) (lf 10994736881380318609451) (lf 106115557171377) (lf 8523620447)) (node (node (lf 3246879176145877762056) (lf 3195229) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 106114751783085) (lf 48933703852103) (lf 6778806309)) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (lf 8120639513) (lf 5436465227) (lf 7449960491))) (node (node (node (lf 1351813) (lf 16980353213) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 126456722931776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 52233044189211)) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (lf 3020251173) (lf 5033730115) (lf 140202833862815)) (node (node (lf 32437673615379) (lf 1089543) (lf 32437673615379) (lf 32437673615379)) (lf 3825623077) (lf 128107132035269) (lf 495453140528185382)) (node (node (lf 8191210140627843104918) (lf 15033171985) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120780440) (lf 16040714443) (lf 7181475917))) (node (node (node (lf 110512261243017) (lf 1153061708313116862) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 128657491050586) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117047) (lf 1810525)) (node (node (lf 172051) (lf 3195179) (lf 172051) (lf 172051)) (lf 3288719403) (lf 6778593349) (lf 436900846807679008)) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680279) (lf 12175328519692063703115) (lf 57731273498665)) (node (node (lf 123705863938201) (lf 102264782405656) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 123709085573321) (lf 7449927727))) (node (node (node (lf 1679493) (lf 3162371) (lf 1679493) (lf 1679493)) (node (lf 128104984289445) (lf 136354877866086) (lf 128104984289445) (lf 128104984289445)) (lf 35738356228145) (lf 123709890977997)) (node (node (lf 3691241495) (lf 3195205) (lf 3691241495) (lf 3691241495)) (lf 12819226795) (lf 56630151028807) (lf 9445746397716005191840)) (node (node (lf 10805813403) (lf 13422362631) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 5167996997) (lf 136904835916005)) (node (node (lf 3615787041520735256611) (lf 123156577386536) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860061) (lf 5906153494) (lf 140203773452463)))) (node (node (node (node (lf 1204357) (lf 17249018041) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 119859250413626) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1135012671898615964) (lf 66526963769417)) (node (node (lf 1695903) (lf 3211535) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 141300197728417) (lf 6376087631)) (node (node (lf 119307817394327) (lf 3211615) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912544912) (lf 3837319124235667931144) (lf 15638241477)) (node (node (lf 6375596055) (lf 11274616849) (lf 6375596055) (lf 6375596055)) (lf 66524279021593) (lf 5302214727) (lf 495454789460115498))) (node (node (node (lf 188423) (lf 8523726942) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 139650862661696) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 50583642390554)) (node (node (lf 1812127763) (lf 3244321) (lf 1812127763) (lf 1812127763)) (lf 401453) (lf 6644392003) (lf 1008928926708908190)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422855189) (lf 128107132035209) (lf 128108608413863)) (node (node (lf 53330676293663) (lf 15435874321) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399003) (lf 8781650092566125297862) (lf 827437))) (node (node (node (lf 237585) (lf 141304359002305) (lf 237585) (lf 237585)) (node (lf 2066251531580122365960) (lf 125359358771296) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 105015911309471) (lf 6241869901)) (node (node (lf 237589) (lf 3178801) (lf 237589) (lf 237589)) (lf 3154468903) (lf 125907571876035) (lf 123710025179345)) (node (node (lf 1286173) (lf 1105937) (lf 1286173) (lf 1286173)) (lf 279253966913945622) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 8264866511433774596240) (lf 123155503644696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 1008921229322158224) (lf 61030076833839))) (node (node (node (lf 918828892453732484) (lf 3227907) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 138554169589866) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064666468384) (lf 139103053766813)) (node (node (lf 100615985504407) (lf 3162439) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 6912794691) (lf 6913040483)) (node (node (lf 10805813397) (lf 15033171975) (lf 10805813397) (lf 10805813397)) (lf 8120639543) (lf 663629) (lf 136904835915945)) (node (node (lf 93469629776035) (lf 136350717116456) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311917) (lf 794713) (lf 1144045712696787118)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 128655343566906) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 136904298930377)) (node (node (lf 139273) (lf 3326223) (lf 139273) (lf 139273)) (lf 129204361715875) (lf 7121298999747529801888) (lf 69825364451359)) (node (node (lf 7969714099905612644488) (lf 3228003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 483379) (lf 119310502125765) (lf 127558718357668)) (node (node (lf 12819112095) (lf 12482723857) (lf 12819112095) (lf 12819112095)) (lf 101717107875993) (lf 7449731143) (lf 130857655943338))) (node (node (node (lf 1237127) (lf 69826371108926) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 126457259802696) (lf 127005875314855) (lf 127005875314855)) (lf 96114251527134608856825886) (lf 121510733373595)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 13624729795) (lf 1843297)) (node (node (lf 102815008792731) (lf 12885991488) (lf 102815008792731) (lf 102815008792731)) (lf 32989107339300) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 53330676293657) (lf 16643981329) (lf 53330676293657) (lf 53330676293657)) (lf 2287666513556575436826) (lf 6510223439) (lf 13429788190295175299116))) (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 3837174995301750308872) (lf 138553498501216) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551833775) (lf 6510321741)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 8412634141899923931268) (lf 123710025113761)) (node (node (lf 6241361947) (lf 11274616839) (lf 6241361947) (lf 6241361947)) (lf 105015777091751) (lf 129206509461699) (lf 7047258153)) (node (node (lf 2617548835) (lf 136349643374616) (lf 2617548835) (lf 2617548835)) (lf 4362575931) (lf 6174736404) (lf 69826438291503))) (node (node (node (lf 385031) (lf 3326211) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 139654889193596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421873) (lf 1135028616763637916)) (node (node (lf 819742003801809030) (lf 3162443) (lf 819742003801809030) (lf 819742003801809030)) (lf 3288719401) (lf 127007083520195) (lf 7181492323)) (node (node (lf 14832345237) (lf 15435874311) (lf 14832345237) (lf 14832345237)) (lf 31339772715033) (lf 14027432139) (lf 128108474212521)) (node (node (lf 3020202019) (lf 105565330604086) (lf 3020202019) (lf 3020202019)) (lf 95509714830349899919622172) (lf 6510288969) (lf 860209)))) (node (node (node (node (lf 1597603) (lf 8389361724) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 109964048269376) (lf 30239724199971) (lf 30239724199971)) (lf 69823350956087) (lf 136354476007624)) (node (node (lf 1187977) (lf 3277079) (lf 1187977) (lf 1187977)) (lf 1053937981860438178) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405347) (lf 128107132035271) (lf 61029808136231)) (node (node (lf 14966579355) (lf 13422362641) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 14966989007) (lf 1024107))) (node (node (node (lf 40134926082057) (lf 140203773386943) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 139651399532616) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 122060556427418)) (node (node (lf 1220629) (lf 3227943) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 55530236715075) (lf 53332689952801)) (node (node (lf 120409073885339) (lf 15301910628) (lf 120409073885339) (lf 120409073885339)) (lf 32989107224596) (lf 58829979623499) (lf 1908841)) (node (node (lf 106113677910169) (lf 17046683665) (lf 106113677910169) (lf 106113677910169)) (lf 270248416591036442) (lf 6510223433) (lf 7449960527))) (node (node (node (lf 1417361) (lf 1157564759124410592) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 136354743648356) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588483047582) (lf 68725987057693)) (node (node (lf 2080579607) (lf 3277119) (lf 2080579607) (lf 2080579607)) (lf 11879702695) (lf 1630279) (lf 141302345441489)) (node (node (lf 4093878293) (lf 12482723847) (lf 4093878293) (lf 4093878293)) (lf 104465954168982) (lf 1053955576194228418) (lf 8121032777)) (node (node (lf 2886000675) (lf 102265856147496) (lf 2886000675) (lf 2886000675)) (lf 4094124077) (lf 6376071191) (lf 131407411994799))) (node (node (node (lf 9961593105864873607174) (lf 3227913) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831894059) (lf 141300197744825) (lf 53332690034767)) (node (node (lf 31337759301653) (lf 3342667) (lf 31337759301653) (lf 31337759301653)) (lf 4362477613) (lf 1035941177416278150) (lf 7181459491)) (node (node (lf 2214846491) (lf 16643981319) (lf 2214846491) (lf 2214846491)) (lf 4362543129) (lf 14832771277) (lf 1049465172316979368)) (node (node (lf 6778331173) (lf 125356540198966) (lf 6778331173) (lf 6778331173)) (lf 139100906021037) (lf 5973286937) (lf 802866))))) (node (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 139650191573046) (lf 125905692565667) (lf 125905692565667)) (lf 1135012671898730668) (lf 8120901705)) (node (node (lf 1433735) (lf 3293453) (lf 1433735) (lf 1433735)) (lf 10994736881380184383522) (lf 141300197728441) (lf 6510338079)) (node (node (lf 119307280507029) (lf 3277149) (lf 119307280507029) (lf 119307280507029)) (lf 106114751783081) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 5436465223) (lf 7181459531))) (node (node (node (lf 1613957) (lf 140754468700348) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 128655746220096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 51683221266506)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (lf 368683) (lf 6644342851) (lf 140202699612367)) (node (node (lf 50029859659795) (lf 1106053) (lf 50029859659795) (lf 50029859659795)) (lf 3825623061) (lf 128107668906181) (lf 495452590436827174)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 1116994424628641944) (lf 14966972615) (lf 7181475885))) (node (node (node (lf 6198790635083801870468) (lf 140203706269886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 6510321755)) (node (node (lf 1946361877) (lf 3244331) (lf 1946361877) (lf 1946361877)) (lf 3288719399) (lf 6778626117) (lf 436899747296051232)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 30239992635415) (lf 113813212455107) (lf 8121032807)) (node (node (lf 123708011454621) (lf 105563317338136) (lf 123708011454621) (lf 123708011454621)) (lf 105015911211163) (lf 123709085556937) (lf 8523735119))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 138553901154406) (lf 128105521160357) (lf 128105521160357)) (lf 35738356162593) (lf 139103322218715)) (node (node (lf 84022336846697872777953286) (lf 3227973) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040452267) (lf 6912811079) (lf 9445746397716005126304)) (node (node (lf 10537361557) (lf 13422878792) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 630859) (lf 128108608659657)) (node (node (lf 11208532131) (lf 125355600674856) (lf 11208532131) (lf 11208532131)) (lf 4362575917) (lf 51682952658966) (lf 1144045712696983758)))) (node (node (node (node (lf 1335429) (lf 16712016089) (lf 1335429) (lf 1335429)) (node (lf 1026915284316102788) (lf 123157785346106) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1564735) (lf 53332287234073)) (node (node (lf 1695919) (lf 3244303) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 141300197695665) (lf 8523604059)) (node (node (lf 101715094462601) (lf 3318163) (lf 101715094462601) (lf 101715094462601)) (lf 864788446912512144) (lf 3837319128084159971336) (lf 15638241445)) (node (node (lf 6375858207) (lf 11275477032) (lf 6375858207) (lf 6375858207)) (lf 106115288719529) (lf 6375989323) (lf 131407411765419))) (node (node (node (lf 319495) (lf 8523726910) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 119860189937736) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 51683154018330)) (node (node (lf 3422740499) (lf 3277089) (lf 3422740499) (lf 3422740499)) (lf 4094009381) (lf 441393450110713923) (lf 1144037465621479582)) (node (node (lf 10404368998033204142098) (lf 11275378728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094107669) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 35736342732825) (lf 15436226662) (lf 35736342732825) (lf 35736342732825)) (lf 33539064487979) (lf 1712209) (lf 1024077))) (node (node (node (lf 368657) (lf 141304358969569) (lf 368657) (lf 368657)) (node (lf 3837174995301750325284) (lf 126458870415456) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551866551) (lf 8389369947)) (node (node (lf 86321931657363) (lf 3211569) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 125907840311491) (lf 141302345490649)) (node (node (lf 2214830107) (lf 1187975) (lf 2214830107) (lf 2214830107)) (lf 252231819058266134) (lf 129206375243971) (lf 66527500754985)) (node (node (lf 8265006124671624773776) (lf 125354526933016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103366643761306) (lf 1008921229187940496) (lf 69826438324303))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 139653681234026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292768064398032928) (lf 139103322218701)) (node (node (lf 100615985488019) (lf 3211591) (lf 100615985488019) (lf 100615985488019)) (lf 8781505959783715651750) (lf 6912860231) (lf 7181475939)) (node (node (lf 12684894365) (lf 15033491552) (lf 12684894365) (lf 12684894365)) (lf 35737953558569) (lf 6241755205) (lf 128108608430249)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 729161) (lf 1144045712428351662)))) (node (node (node (node (lf 1597575) (lf 1153058409375531192) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 136351925076026) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 123709622395033)) (node (node (lf 270353) (lf 3162391) (lf 270353) (lf 270353)) (lf 129205167055019) (lf 9445602264933595545776) (lf 8523604047)) (node (node (lf 7969822190145161576596) (lf 3309923) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 417827) (lf 128106595147973) (lf 1892455)) (node (node (lf 14966595743) (lf 12483436602) (lf 14966595743) (lf 14966595743)) (lf 136901614297257) (lf 7449862223) (lf 15772237994))) (node (node (node (lf 1368199) (lf 141304358887647) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 128656283091016) (lf 100617059360931) (lf 100617059360931)) (lf 96114251522628260181950494) (lf 122610245001371)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 111063963566275) (lf 53332690051153)) (node (node (lf 120407194837147) (lf 13422862408) (lf 120407194837147) (lf 120407194837147)) (lf 32989107339284) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 87045020344130017658339344) (lf 16644186232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205636650) (lf 53331750395977) (lf 1957999))) (node (node (node (lf 630829) (lf 141304224751809) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 139653010145376) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833759) (lf 8389402717)) (node (node (lf 30238247673875) (lf 3309885) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 1026930679425286276) (lf 141302345490593)) (node (node (lf 2214830101) (lf 11275395112) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 2885984291) (lf 138548666662936) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 5906137108) (lf 110621361574202983892762670))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (lf 8560118009301034107016) (lf 106115691421857) (lf 1135030266232406172)) (node (node (lf 819742003734659206) (lf 3195211) (lf 819742003734659206) (lf 819742003734659206)) (lf 4362477615) (lf 127007486189767) (lf 6913024067)) (node (node (lf 14832607389) (lf 15436144742) (lf 14832607389) (lf 14832607389)) (lf 66524279136297) (lf 13758980293) (lf 136904835670185)) (node (node (lf 6778298403) (lf 109963377180726) (lf 6778298403) (lf 6778298403)) (lf 106115557187757) (lf 8120967257) (lf 663601)))) (node (node (node (node (lf 873787397950718084) (lf 17249050845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 119859653066816) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956079) (lf 136354476007576)) (node (node (lf 1319057) (lf 3326231) (lf 1319057) (lf 1319057)) (lf 1053944578930204834) (lf 9445602263833815416992) (lf 140202833862875)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 114912455614601) (lf 495453140528414790)) (node (node (lf 12819095703) (lf 13422960712) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 16040730831) (lf 876621))) (node (node (node (lf 9740061028098951421958) (lf 140754603065566) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 6715398561535624495238) (lf 123159932829786) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117051) (lf 999920078253801626)) (node (node (lf 1677893651) (lf 3309863) (lf 1677893651) (lf 1677893651)) (lf 12684992677) (lf 5167947843) (lf 436900847076180048)) (node (node (lf 102815008776339) (lf 15436128358) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 58829979607107) (lf 7047274597)) (node (node (lf 123705863954585) (lf 17046839422) (lf 123705863954585) (lf 123705863954585)) (lf 279255615845777434) (lf 101553310987325458780586000) (lf 7449960495))) (node (node (node (lf 1679505) (lf 1157564759124410560) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 138553766936676) (lf 101716168335497) (lf 101716168335497)) (lf 9371806279240076607646) (lf 8389369933)) (node (node (lf 3691192343) (lf 3309887) (lf 3691192343) (lf 3691192343)) (lf 12819243183) (lf 4899528771) (lf 141302345375905)) (node (node (lf 6241361941) (lf 12483354682) (lf 6241361941) (lf 6241361941)) (lf 101167352037526) (lf 1053962173398221003) (lf 8121032745)) (node (node (lf 3422871587) (lf 105564391079976) (lf 3422871587) (lf 3422871587)) (lf 4094124061) (lf 6375923735) (lf 140203773485263))) (node (node (node (lf 1302673) (lf 3178765) (lf 1302673) (lf 1302673)) (lf 58827831861283) (lf 106115691323553) (lf 69825498701915)) (node (node (lf 3246879176145877778452) (lf 3178833) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4362477609) (lf 1035941177349128326) (lf 106993846205060452603936802)) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (lf 8120705081) (lf 14832738501) (lf 1117020816129196200)) (node (node (lf 6778363941) (lf 126456051843126) (lf 6778363941) (lf 6778363941)) (lf 139100906021021) (lf 8120901657) (lf 2072825))))) (node (node (node (node (node (lf 548899) (lf 17249018089) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 105565599039546) (lf 125905692598437) (lf 125905692598437)) (lf 1135012671898730652) (lf 5973286937)) (node (node (lf 1695879) (lf 3326221) (lf 1695879) (lf 1695879)) (lf 102816082665643) (lf 106115557105825) (lf 69825498701903)) (node (node (lf 88520954929289) (lf 3342685) (lf 88520954929289) (lf 88520954929289)) (lf 106114751766697) (lf 44535120437257) (lf 6778560549)) (node (node (lf 6375596059) (lf 10200743953) (lf 6375596059) (lf 6375596059)) (lf 66524816023593) (lf 6376005711) (lf 7181459499))) (node (node (node (lf 1105927) (lf 2089087) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 423388948615217178)) (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (lf 3288703013) (lf 5033746499) (lf 140202699612319)) (node (node (lf 50031738740763) (lf 1089553) (lf 50031738740763) (lf 50031738740763)) (lf 4094058533) (lf 128106595131529) (lf 131407277777095)) (node (node (lf 35736342749209) (lf 15301640209) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120665752) (lf 16040714439) (lf 1024101))) (node (node (node (lf 7379382255801213173892) (lf 141304359002361) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 53332555817037)) (node (node (lf 1946361877) (lf 3260715) (lf 1946361877) (lf 1946361877)) (lf 4228259887) (lf 11953940561512800755778) (lf 123710025212121)) (node (node (lf 981871590655615122) (lf 139271) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307581975) (lf 120410416455883) (lf 7047274569)) (node (node (lf 123708011454617) (lf 109961363914776) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637226) (lf 941365585509941392) (lf 8523735087))) (node (node (node (lf 1679517) (lf 3195139) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 139653412798566) (lf 128105521225897) (lf 128105521225897)) (lf 292768064666533936) (lf 123709890977949)) (node (node (lf 87421443301523) (lf 3260741) (lf 87421443301523) (lf 87421443301523)) (lf 12819226791) (lf 5302181955) (lf 9445746397715736690848)) (node (node (lf 12684861595) (lf 14630469639) (lf 12684861595) (lf 12684861595)) (lf 3825655849) (lf 5436448837) (lf 128108608659625)) (node (node (lf 11476967587) (lf 126455112319016) (lf 11476967587) (lf 11476967587)) (lf 4362575901) (lf 6308806678) (lf 1144045712696983726)))) (node (node (node (node (lf 1597573) (lf 16712016057) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 66526963769369)) (node (node (lf 927837191354318982) (lf 3260687) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 141300197695649) (lf 6376087583)) (node (node (lf 119309428007063) (lf 3342687) (lf 119309428007063) (lf 119309428007063)) (lf 864788446778294416) (lf 3837319128084159954952) (lf 128108474179749)) (node (node (lf 10805829787) (lf 12214255633) (lf 10805829787) (lf 10805829787)) (lf 106115288719513) (lf 7449731147) (lf 15973834954))) (node (node (node (lf 581639) (lf 8523595838) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 123158724870216) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 122610379350219)) (node (node (lf 3422773267) (lf 3178789) (lf 3422773267) (lf 3422773267)) (lf 368677) (lf 13356277955) (lf 1144037465621381278)) (node (node (lf 10404369013426501156891) (lf 12214902838) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825508373) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 53328528777241) (lf 15704342545) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115755) (lf 53331750412361) (lf 1024045))) (node (node (node (lf 630801) (lf 141304358969537) (lf 630801) (lf 630801)) (node (lf 3837174991453258285064) (lf 128657893703776) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551866543) (lf 6241869853)) (node (node (lf 85771907383428) (lf 3309873) (lf 85771907383428) (lf 85771907383428)) (lf 7449468971) (lf 125907840344261) (lf 123710025179297)) (node (node (lf 1946378261) (lf 10200743943) (lf 1946378261) (lf 1946378261)) (lf 279253966913847318) (lf 129207314784459) (lf 8121032805)) (node (node (lf 8265006124671490523280) (lf 126454038577176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 104466155389082) (lf 6241689621) (lf 69826438324271))) (node (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292766964886405152) (lf 139103322218653)) (node (node (lf 6715326495144419672198) (lf 3227975) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1450033) (lf 98531217785703672605851654) (lf 6778806339)) (node (node (lf 14832378013) (lf 15301640199) (lf 14832378013) (lf 14832378013)) (lf 35737953558553) (lf 630853) (lf 136904835899593)) (node (node (lf 2751766563) (lf 139649252048936) (lf 2751766563) (lf 2751766563)) (lf 8389107757) (lf 991321) (lf 909393)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 138550948364346) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 136904298930329)) (node (node (lf 401425) (lf 3211543) (lf 401425) (lf 401425)) (lf 129205167022243) (lf 9445602264933595545760) (lf 8523603999)) (node (node (lf 7969822186296669536392) (lf 3309933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 417811) (lf 110514274869385) (lf 61029808365639)) (node (node (lf 10671579287) (lf 12885426193) (lf 10671579287) (lf 10671579287)) (lf 136901614297241) (lf 14027448523) (lf 130857655943338))) (node (node (node (lf 1630343) (lf 141304358887615) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 136352864600136) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 122060556427466)) (node (node (lf 10403111059) (lf 3162407) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 1613893) (lf 53332690051105)) (node (node (lf 102814874558611) (lf 14630821978) (lf 102814874558611) (lf 102814874558611)) (lf 30789681315860) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 87046200935750735069642768) (lf 16912449553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279256166205636634) (lf 5436448841) (lf 7449960551))) (node (node (node (lf 1207006484530167824) (lf 141304224555201) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 101716168335525) (lf 126459138850916) (lf 101716168335525) (lf 101716168335525)) (lf 7084410014100092207262) (lf 6510321693)) (node (node (lf 1677910035) (lf 3162431) (lf 1677910035) (lf 1677910035)) (lf 4058562945784431853606) (lf 1026932878448541828) (lf 123709890896033)) (node (node (lf 4093911069) (lf 12214255623) (lf 4093911069) (lf 4093911069)) (lf 105015642742935) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 3422855203) (lf 139648178307096) (lf 3422855203) (lf 3422855203)) (lf 35738222026781) (lf 6174572564) (lf 140203773485287))) (node (node (node (lf 647199) (lf 3178761) (lf 647199) (lf 647199)) (lf 1400875) (lf 141300197744829) (lf 1826911)) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 127007486173379) (lf 6913024035)) (node (node (lf 8117414157133615939732) (lf 15704342535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136281) (lf 14832738507) (lf 1117020816129425608)) (node (node (lf 3020234789) (lf 119858981978166) (lf 3020234789) (lf 3020234789)) (lf 106115557187741) (lf 6510288921) (lf 60480119504944)))) (node (node (node (node (lf 1122437) (lf 17249050813) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 123158187999296) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 136354006106264)) (node (node (lf 1450129) (lf 3162395) (lf 1450129) (lf 1450129)) (lf 1417261) (lf 1597507) (lf 123710025195679)) (node (node (lf 32437539397651) (lf 3187075) (lf 32437539397651) (lf 32437539397651)) (lf 3959840803) (lf 119310502125705) (lf 495453140528414758)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 13893198023) (lf 876589))) (node (node (node (lf 9740205143287027277830) (lf 140754603065534) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8486285992611741450374) (lf 125358956118106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372719) (lf 120960977551514)) (node (node (lf 1677893651) (lf 3326247) (lf 1677893651) (lf 1677893651)) (lf 846773498580123812) (lf 6778560579) (lf 436900847076180000)) (node (node (lf 120407194820755) (lf 15704563818) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930775) (lf 12175256455500821782594) (lf 66527500755045)) (node (node (lf 123708011454623) (lf 92369177608216) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559979) (lf 114912858317001) (lf 8523735143))) (node (node (node (lf 1286277) (lf 1157564758855778496) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 139653278580836) (lf 128105521160359) (lf 128105521160359)) (lf 1581121) (lf 8389369885)) (node (node (lf 2080563219) (lf 3350935) (lf 2080563219) (lf 2080563219)) (lf 16040468655) (lf 56629748359235) (lf 9445746397716005191888)) (node (node (lf 6241624093) (lf 12885426183) (lf 6241624093) (lf 6241624093)) (lf 855785096552431766) (lf 1679437) (lf 7047028777)) (node (node (lf 6644097059) (lf 109962437656616) (lf 6644097059) (lf 6644097059)) (lf 8389107771) (lf 6308954182) (lf 140203773485231))) (node (node (node (lf 1433745) (lf 3195149) (lf 1433745) (lf 1433745)) (lf 10994520702001000833058) (lf 141300197744817) (lf 53332690034719)) (node (node (lf 3246879172297385738248) (lf 3211601) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 91880723694654925561987088) (lf 1646665) (lf 1876069)) (node (node (lf 4228128799) (lf 16912449543) (lf 4228128799) (lf 4228128799)) (lf 3825541145) (lf 990906280989769924) (lf 1117020815994978472)) (node (node (lf 10773348923201055662114) (lf 128655075131446) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472877) (lf 6510288969) (lf 2040037))))) (node (node (node (node (node (lf 1161964990027153414) (lf 17249018073) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 774711505958748292) (lf 109963645616186) (lf 774711505958748292) (lf 774711505958748292)) (lf 1135011022429847708) (lf 8120901657)) (node (node (lf 1433759) (lf 3162383) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 141300197728433) (lf 69825498701855)) (node (node (lf 101715631349911) (lf 3162463) (lf 101715631349911) (lf 101715631349911)) (lf 797232803100295312) (lf 3837319128084159971396) (lf 468429893160960036)) (node (node (lf 4228112407) (lf 10201735192) (lf 4228112407) (lf 4228112407)) (lf 66524816023577) (lf 7449747535) (lf 61030076801099))) (node (node (node (lf 73735) (lf 69826438225983) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 138551351017536) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 51683221266458)) (node (node (lf 3422724115) (lf 3211553) (lf 3422724115) (lf 3422724115)) (lf 4094042157) (lf 6644359235) (lf 1144037465621479630)) (node (node (lf 50031738707987) (lf 1187973) (lf 50031738707987) (lf 50031738707987)) (lf 4094058517) (lf 128107668971721) (lf 131407277777063)) (node (node (lf 53328528793625) (lf 15302008932) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 16040845519) (lf 827469))) (node (node (node (lf 7379454313395251101828) (lf 141304359002337) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 139652607492186) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309487) (lf 68725987057755)) (node (node (lf 204821) (lf 3309867) (lf 204821) (lf 204821)) (lf 7449485359) (lf 112713432342723) (lf 141302345490653)) (node (node (lf 981886983952629915) (lf 1187847) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253966913945638) (lf 129206509478091) (lf 7047274537)) (node (node (lf 7084274890716363292816) (lf 119856968712216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637210) (lf 1008921229322190992) (lf 69826438324327))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 136355146301546) (lf 128104984289417) (lf 128104984289417)) (lf 292768064666533920) (lf 139103053766861)) (node (node (lf 100615582834835) (lf 3342661) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 56630151012419) (lf 9445746396616225063072)) (node (node (lf 14832345243) (lf 14630838362) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 6241787981) (lf 136904835915977)) (node (node (lf 11476983971) (lf 128654135607336) (lf 11476983971) (lf 11476983971)) (lf 8389140541) (lf 1777753) (lf 1076488969238724782)))) (node (node (node (node (lf 1204359) (lf 16711884985) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 126456320278586) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 66526426767385)) (node (node (lf 1187857) (lf 3293455) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 141300197630113) (lf 69825364451407)) (node (node (lf 6789122479188201341064) (lf 3195235) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 450611) (lf 114912455614661) (lf 15369543845)) (node (node (lf 10805829783) (lf 12215001142) (lf 10805829783) (lf 10805829783)) (lf 136902151184567) (lf 6375989319) (lf 15973834922))) (node (node (node (lf 1122439) (lf 69826371108926) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 125357748158536) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856891422) (lf 122610379350171)) (node (node (lf 225194276496244755) (lf 3195173) (lf 225194276496244755) (lf 225194276496244755)) (lf 499757) (lf 13624713411) (lf 1144036915530023070)) (node (node (lf 10404369013426501148690) (lf 12483338298) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4093943829) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 53330676293661) (lf 15704662122) (lf 53330676293661) (lf 53330676293661)) (lf 34638576115739) (lf 5436465225) (lf 8389435437))) (node (node (node (lf 368669) (lf 141304358772929) (lf 368669) (lf 368669)) (node (lf 3837174995301750325256) (lf 136354475212896) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551866527) (lf 68725718605853)) (node (node (lf 85772108734596) (lf 3178813) (lf 85772108734596) (lf 85772108734596)) (lf 4228243495) (lf 918844288368394372) (lf 141302345490641)) (node (node (lf 4093878299) (lf 10201653272) (lf 4093878299) (lf 4093878299)) (lf 279253416822489110) (lf 120410416439491) (lf 7047258185)) (node (node (lf 1335331) (lf 128653061865496) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 6174736452) (lf 69826438291535))) (node (node (node (lf 647185) (lf 3293443) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 139654620758136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421881) (lf 1008927827197264028)) (node (node (lf 711652314142883974) (lf 3342663) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737416622121) (lf 113812943986883) (lf 6778806307)) (node (node (lf 12684861589) (lf 15301927012) (lf 12684861589) (lf 12684861589)) (lf 66524816023607) (lf 761933) (lf 136904835899561)) (node (node (lf 55528088969251) (lf 102266795671606) (lf 55528088969251) (lf 55528088969251)) (lf 8389107741) (lf 729113) (lf 909361)))) (node (node (node (node (lf 1597587) (lf 8389369917) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 139650460008506) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 136903761928345)) (node (node (lf 663569) (lf 3227927) (lf 663569) (lf 663569)) (lf 837765199746654370) (lf 9445602264933595480224) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959873587) (lf 119311039013063) (lf 56631493189671)) (node (node (lf 12819095707) (lf 12886089792) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 14027448519) (lf 876645))) (node (node (node (lf 1122313) (lf 141304358756543) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 138551887888456) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 999920078253801626)) (node (node (lf 84672462880915) (lf 3211559) (lf 84672462880915) (lf 84672462880915)) (lf 11879686309) (lf 4899512387) (lf 53332690018385)) (node (node (lf 120407060603027) (lf 15033475168) (lf 120407060603027) (lf 120407060603027)) (lf 32988704571412) (lf 1663051) (lf 130857387475110)) (node (node (lf 87046201075363972919820304) (lf 16912621692) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279256166205571098) (lf 6510223437) (lf 8523735147))) (node (node (node (lf 1286289) (lf 141303956119745) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 128658162139236) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751483038) (lf 68725987057741)) (node (node (lf 30238650343447) (lf 3211583) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 1026932878649892996) (lf 141302345474209)) (node (node (lf 6241394717) (lf 12214919222) (lf 6241394717) (lf 6241394717)) (lf 104465954168998) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 6644080675) (lf 100066832859176) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 50583441014804) (lf 131407411994831))) (node (node (node (lf 647215) (lf 3211529) (lf 647215) (lf 647215)) (lf 58827831877675) (lf 106115691389089) (lf 6510338139)) (node (node (lf 18143619768341) (lf 3260747) (lf 18143619768341) (lf 18143619768341)) (lf 3288703017) (lf 927851487757353094) (lf 7181459523)) (node (node (lf 1302559) (lf 15704580202) (lf 1302559) (lf 1302559)) (lf 4362543145) (lf 14027432133) (lf 1117020816129425576)) (node (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 8120901705) (lf 811059)))) (node (node (node (node (lf 1220741) (lf 141304224522429) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 125357211287616) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 1794139)) (node (node (lf 1712273) (lf 3195163) (lf 1712273) (lf 1712273)) (lf 3288703019) (lf 4765294659) (lf 140202833862863)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 128106595147913) (lf 468430992672604198)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 1116998273120780456) (lf 14966972619) (lf 8389484645))) (node (node (node (lf 9740205152083120300038) (lf 140754602934462) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8486322024707362447494) (lf 126458467762266) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691372703) (lf 122060489179290)) (node (node (lf 1946329107) (lf 3162411) (lf 1946329107) (lf 1946329107)) (lf 1433647) (lf 5167980613) (lf 436900847076114464)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680295) (lf 12175328513094859710530) (lf 57731273498697)) (node (node (lf 106113677893785) (lf 100065759117336) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 123709085573325) (lf 7449927759))) (node (node (node (lf 1417349) (lf 1157563659344150720) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 128658296356966) (lf 128104447402121) (lf 128104447402121)) (lf 35738356260897) (lf 105181121531399715726917660)) (node (node (lf 3691175955) (lf 3178821) (lf 3691175955) (lf 3691175955)) (lf 11745452199) (lf 5302198343) (lf 8302034753247350751392)) (node (node (lf 3394471143134332141588) (lf 12886007872) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465886920854) (lf 5436448843) (lf 66527500509225)) (node (node (lf 6644129827) (lf 119858042454056) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 6308954134) (lf 140203773452495))) (node (node (node (lf 1695889) (lf 3244301) (lf 1695889) (lf 1695889)) (lf 10994736874783114616866) (lf 141300197744801) (lf 6510338127)) (node (node (lf 3246879176145877778440) (lf 3342673) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 97318524526761) (lf 44535120453701) (lf 6778806341)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 8120639529) (lf 1695823) (lf 1925227)) (node (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 8120967257) (lf 2072805))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b2612c3d71325308e04e809b10922e6a610c7b50de21c6a60fc5b90c121aea60ec30f0661306e22f86bc980718346014c1996fa1e3257dcafb00f1305e0638334982b1ba45704c138bfa16e435d4c1183f20cc2607c7ff134d1b1e31187f9105214dc3c387b30d8d2e863d987b70d8f1e344d746c580fe01ec36386c50d5921ae1e389928d8f016c02b86c70ce61a6c338486382a61af2363c07b00fe1b14354862f0c5a187c4d18ba10cea190404e809900fa01645d187fb0ffe208430c861b0f1a1e4c07a87d5157e264c14b83110032073c0f281e70d8e1ddc1348391131e17a44a3808f0bbe17742e785d10146038424f80c9000e2184434886310d62294450812b181e11740d986bc981f263c4cb840d17f30f441da46c7813e026403f894b00b6249c27d84d50a5d1b16320809b01321b143638bf9136617b4606c5d1181702e40888c09818e261a603c117130d30162f68b9c97432fe44d985ed0d8e19045d085ed0136026408880b90ba1300e0d886bc97f30264363809b17f2045c4c385ef180319045ce4bf98d8e190404d809906c22fec4c38111073a0e6c05c898b17f2265a5ffc1f906692ff62f585d097f717bc5ce4bf98ff61ff44db89a707ce2fde0fc833897e70bec12746c78cea1b1c5f989a297eb1fec4d94bf38bd22fba363c0d10cea1b1c5f889b28d8f19d436380d117e6261c2f785de97e7026c04c8057124e2fcc0738395019a04625f9c0d10136026403d894b131e03cc1878015016202d408c8361073a0e6c4c5899700fa01641a58349042e102c20c840d135626ec4c9883d079a1f5414c4bf18bda177a5f7c0d10bbd2fb606d85de97d713042e74be98d361b8a5f3c7b710512f963d9883a97c708dc39b4be18ab218fa5efc7c70e352f763408828960f13045834bdb862e0d225ecc7c70e392f5e33a863497ab10341a44bd3862e1fe25e8c30f06952f3e0d580c301f52f3600388b7157b247c432486790ce12f455e4ab5956a01e25e5c2ab054a11b23c4c30f069114f63c485630a792f263e38b72978f06a420b846a973f027404d837b06d22e7c4cb4bc581860cca5e1c0c70ba52f061e88466977f251c04780d301ae2a3a5dec37b06220f441984bbb95ba263a5dcc7ff134e2ede3cb89ae976b1dac3964bb384620d7a5d7c87b00a92e8e4d78baf17452ec633a86e2975f1ffc3cb89a6975b027404d836106d2124421a898e97570f3c40c4ba987ba20625d3c43b092d2aa64318aa8974b138c2ee4ba3973226da5d0cb9d130d2e7e5cd898e973b031c2e84b9b888212625ccc799135d2e5e1f38818972b031c199453984ee09ec3138623023e049c29d8539154523c648e88f0880b12bc2b984d488071014031840297270e2c5c8c23104e12c261ff8b08971f0e2c1ab4b8d907620fc2228ae4971715ec26a4b8986fa2e1e01c8100957719a455d4b85888220fa5c1c397038a045a5c0c4f30e592dfe39c873296fb1ecc4144b7b841a1cda5bcc4d90e6d2dde106834696eb108c5a04b73883220aa5b8c20d06b52dbe3408b6d883220b25b5c079085a2da6446891711b12d9e3788b658e862d8e271871a966b161459a4907923a241a448c303092121ce03c887311212d861ee83b496bf16e43604b5d8cee189a5adc5b90cea1b025acc14107992d5e3e7882896ab0f9c2334b538d0a20ba5a8c6e90ff12d3e3de8b4d8dd21c6a5a5c6e90f7a2d2639d871c968f10d41ac4b4584621cba5a1c44b078d2d06340882c967f1f7c41d4b3d8fa220aa59dc20d06bd2ce6172808c966f1a143608b358b0e20a2599c67510512cc63f686c2965f0b8c1e64b2d862e0d1a44ec91d11392cae33a882c965320b42c9882a964f01e40958889113f247c44f4b2588d61fcc3604b23852e1e3a590c5dd0b2220a258fc7c310512c76345882c96371d0c58cc6f10e392c5e1eb8818962b0fdc1e34b1386220cd2588c23106b52c3e1878334961b19ec4164b0b88820d62584c3fd00d12c1e2dc850c960b1ef44154b0388160d7a45cc91b11712c06220835e95ff13ac2ee85930e352bf626c85dc95f7222c57cc91b11d92bde37887f895eb1a2427585dc95e7136438d48c59146245c4624af186220f741984aef8de61fe2576c4c10e0d2b962d28ae495d71f842d2808c95d30a543ca4ae784561da43994ae585d20232571c7b514952b8610b871c95bf0a141e44add81c2037c5474adb818e272256cc79714912b5e1e1863e95ab04c41e34ad38ffe2922568c0b906692b3e0b383c6959b21ec5624acb828218e2564c0db06912b1e10b8346958b1ea402a4ac3903620ea560c44f078d2afe41c83c6957b21940034aa1800e07ec5504abb8cce01a255cc5a10f252ade02a81b510fa247c4534ab591122ace02a8ab190ce21f2557c7b50e392ab63cb8a4c9557218c0608aa990c2001a553c5550f252a960648aa3800e2a8602a8861123a21ea54fc553153b1a8c31a4a9b884620aa54cc4c114592a5e2778a958a9e12ca549c81b107d2a4641d884310360f0c31c4a8f843a087c546c00700f2219448f88889517222403c4a89817202da543c4af0f192a161c88116950708c43994a818bee27ca53fc36906f627c253eca7b14b21cec5304a7b8e9a1d0c52a4a798be6292253bc5ed0bd2293a53ac143001201a2539c01f0166058c0a1807b00d1) (q (ReplayFast.packedGroup 6 0x2b9601a8ae481db00c407640ef806203ba078c03101e108fe019823e847700cc11d40f3806203ca267c023099d033e00f80ce86130274184420b8042082a0e5c09b039509060198240847b00cc11e44d580461352268c02309a1135e01184d68413008410442078042081a658c09b1961334e00f8cd2913315cc44c440580461012430c6e90de61bd400381fd10c224744564d2d8bf62fb2695c2b1061134a60d8837908cd349e0b986731a4b019c2044d238082045a690c5530c69347e14685530f25347637186dd038a187268dc5530f1934663d98d1796ee1cba68ac5531a271f5c3c64d118aa616a2687c3671591343602081189a17058424a4d0983320f1a36ac6d51045341e14683c49a0b056c40c4887910e01e2681c69b107d340633a883e99ff16ac3604cfd855a0cc267dc65919f30fbc40c4cf785a60b441a34cf5885633ce343882c99e3030c1f7833299df0c3c1b48ced87de2064675c15b066533a62ce878c91070154485888299cf1a2c2ee4ce5861e036c1b3834a99c70834670c0d106952af655e800699bf190431a4ab185fa015455888ca91c7246c4714cdd858a0b0c1a34cdb85260f1266cc1eb0e21335e1e783c491c3247c4704cd58ee6185c4094cd18f66209c6684cd38166058c0664cd18bc613643984ccf83ca0822666c041021d332e1fb88589993079c1e24cc789b21cb2662c0410c2e045a661c0410a6933063d98842997f1ecc3964cbd843a1bd438e4cbb899a1c425b4c7bf0f8201e45b4843099731f1c4144cb78cf620a265ac295078932ce1068268996306340b081c8995f1dcc4094cad8aa21e32655c2df0f1d23a648e88e8995308c41ab4ca7862e108c1da4ca5953620ac20989f0994708dc1af4ca189c6178a64fc6591032055435e4c9d8856326e34a882c9933036c2fc85e0992f27845298a0b05f6104c2324c9588922b92649c2e305313246335866d00d1323e33f86c1191b160c2ee4475890611d41ab4c8b80ca019c2004c898bd2173a643c73d0e3d321621f8c8381d20d62640ca1107ae288a63fc31718fb10341a34b3980662ce2639ca07141631b62fe8bea9777114c41f4b3186220c3c4f74ac592f60232476c6e90dd6297a443c91d110d22662578558911319dc2ee4865908620ec21d885e8f1331b407cc9a70f121b1463783af0cc6268c4d58a77013e026432085cf10ca12d426089870c36266c296853509b21c943b585d10bc217744c580f701b603e4340898f137630e442189970816318a432c9ab075e31bc3318a77134619042e784b50986130425e85d110ca1a0444489ba90fb136463c48658172266c07a89ab128e027c04d8099011e17742ef86bb0d7a136406880a30b0605ec0a9852f021e13b43b5836111d623b44c5891f123621f443288a900aa001c0d981f507c60c4c19848898d8a2edc3ea8ac28f130ebc637866314ee268c4d989a70d8a251c04786410e7a1ba4639861b01ea1e242e784bd0ba21c6c57f871f0bc217741688add01461a0c43dc07901c6223448b88988f13190463783af0cc6268c53b86c5136631cc30d861909b21e244cb89a70e7a173c2618099013e12d429785d1177626ec27586e90e26251c047877718fa177c34188890e3a03243d4805510f62474443807905e61fd435c8947011e1ea43f9805510f624744438079059e0dec2354889928e023c3e080791112247c43e8b31011e06bc5624c7d817231bc1d78663134613a42758a770d8a251c04d8099011e190406885db0146043c35e8361072206a44c7830f151e1c741a387b30816206c4204bbb817226cc4d384e909d61ba439e8713128e026c04c808f0d02177c068810f0eee1ef41c88bbb0e391e261d78c6f0cc6190436289b3134629dc63986190c361c4c04f809b01321e244dd86810b9e177c25a80d10a5e174405c810f072e1dda3c4c9b30e26027c04e809b0132212463b85d10b9e02e425a852f0eee0e5c24c810f1846102c0688789131d31ee188833098ef21245cf4c73934e31cc63b89ba98f303442f04c778dd21cf43898947013e0264047807b00ae252c03f85cf096a130425e8c35133614b457f871f0bc213ec10680d115ba005c258898f0c7e050c63ac44b06bd31ce34085cf096a30d42ee4c71908a20ea61ac09f013213642718c3498df1fec3fe8c6d936e1e944d34c6b852a1e4a634c7a50ffa269a633c5550f1931963d289b698c70bec2354c618de21f1c5704c5f8f662dea62ec30f06d20d2262dc40b105530de2118c37081a26ec424899698b313042834c578faa20ea626c3970921302605a83c6875f1b1404f809b00ae016c320899f181219bc33886e5189a207c1d789ba969f1cec5a7486b8f7a1c6a363c7b310550ebe34586c70c4e20b408d840b075e21aa62ac5370f19314e2718c518b72141a627c6030b9d313642386e4989712d42e74c49882620aa623c7d5176d31163de882898870d143904c4186922b741a34b9f86c22e7a445c88b00f130f627185e0987703440874c099876179c3208c3d0ba2173c6048613133613046074c3f8df21fe261ec05700b619c261dc05700b619ba61cc849170930de04e809b0816103424c899697c3005c0a08be0986b14b44cd4c3381a20d22618c4d901a2178a617c98b172626aa616c7f70e3930ae3f5878c98530f3c2484c278816) (ReplayFast.packedGroup 6 0x35946b98c73105a2972639cd87105a35ec529455f8abe20fc6b28d85141625645068a090c8617a463985cf0ba2189c31184fd097a03240608d909ae335c40944d918bba177c6ba81810ff204a41898d8f90d222826bac6e90dde35d26c2cd850ff6296a6c6c4c511be23a455486f509d9362e212887a9b0b36146b94d898ff627aa6c2cd851b0f17a46c04d859aca360e6bd8d818ff629426bfc1b31afb21c44554d7b8c860c443fc85cf0ba2188c37486ed0dde130406085dd1aeb00b42c484ed000e23ba6b9c7fb148935be18887f9066a31ec37686ef019203041ec8aa9175e35a632884c30b9d359e29f886911e9157e41f855e929b292c3ea8a4c8abf29dc6b28d790abe293c4f48a591486284c4bd8a25062207e44d889791aaa35d41b0838d182e27422afcd791aca29dc6b98d791aca29dc6b38d6908ba157c1b0838d105a109c2128311129a27844f1898912a235bc4ef494d929a031c19a81f9149228f432185d0929b25344c289c91aee271a6bccd6514ee29bc52e8a53130226e44f68a17148e07e4321837f0622173c3fc84c3097a174419886270dde02940a683d91545157e53b855f149e27a44bc89b114b2290c509897b144a35d64bd864303f220b421384251aea0df46bbc6430d761af459a8881115606cc0a586269aeb1af40d18495079e31ea2afc55f1ae7282c4ac89911412190c65b85d10c4e188c2ef882d0d761af40a980a5030204a42c082d31ae3227c545455f8abe0dfc4f089e313be0c444a88989105a109c2128d6f8c861fe42e886270c461bb437786bb014a1604546455f9ace20b44148427084a0c442af89e113c626244a889df0bba190c31185df0ff216442e785d10942028c3c3c6ef1519157e4168425084e20a41888d6f12da26945248a3d0bba190c3fc86230b221aec25487870abe2a2c46a853e9adf0c443aa81f906620f3c24982ed049608345f7835c966f1af459b86511569359e6b38d6d86f60dfc4ed4d67905a104c4ed8a1d143e359c50d4d6b86fe0da44eb4d699a8e20b44fb89d713f227d41bf8d67862207e432183310752189a4bdc3d112f535966b286810d1628ea6b2ca530cee291a6b1c5990b4614ca6b0ca4f12f226c44e886bd0d7606b40d38d5f8b6e16c455a4d5d9422288c20683b49ab7356c4eb8389137d356e1ba8373137935660cc81449aaf08d439b4d5593fe284c6a38a6e9aa70a543c74d518b3e1e32078c19d01e1353e2cc85c897b31bc45ec4d4d8826108c4f84d4b9a8e2f9c4fe4d498332050a6a3c4231059351621183b29a87169c3f586ab810e1ab2353c6ab01121a9a6a0c08501021ab269fc19d01dd34f60ce80f295c72b8c5264d3b8ea21d6c52c40478132011a1c1c38313ae0db44de438387060dac4df4d398f321e9452b4d37927e26cc0344d35938e036c4fa4d33860e0ac43c74d318be6252a695c90b0c8e252a667c06502852c5601a80330e6d25be0f2896e930707e4578497f93f20e544e5497b86220ddc6084977881a0dac23249738aaa12ca4b7c2b3040d25ae18b840d06d62b1a4b3c36b042e093c01e89638bea2fb24abc5eb1749006e498801a92a724b44ab494f9282254a4a5c937129d252649f894a926b250c4a4491f927a247a48ec9331239246e494891a922f24ec48b49139272244a488c92b1221243e497890e921724d4485495f886a2c52046c92701192406493890091bb249446e402f803a00ba012c9210049256e0108cce92470b5c6954047803a011a021c01d0085011600e8044807b024401e403b812200ea01fc091007d00f6013803c8077009c01d403f804e00fa046c9230119004e009808c80230044046400f801e023200dc95f0035255e4ab801a92a725fc00d494f92d6006a4a5c97b003525264c1801a923f25dc00d491d92c6006a48dc94f0035245e4b9801a922725bc00d491192a6006a487c95b0035242e4b3801a9203252c00d48dd9292006a041c08300350206040801a806b00d400d40338066006a017c02f00350096012801a810b021400d40318062006a02ac8dd00a9001e46e80069137237444d48bd91ba22f203cc90b00f121be485886e9103245c4404871922e21c2436c91710d923de48b88f691cb245c472488d92362232434c91b10d122c648d88b0912f246c44b4879923621e237dc91f0df523ce48f890091ab247c47948c1923e2302457c91f115d22fe48e88d4916b247445f4893923a22d2447c91d11251bee48786fa911b244437d488592261bea03cc88f00f12206446807880ab221402a487f90fe0152438c88100a9001e438800690df21bc003486d90da001a434c869000d2da63de8b68994317dc6504add80522b72547c02b151d2e3601a8b8c990f1ba46434bcf86f22f3a5b3c7b516cd33561ce8cd4992b00d464a4cc5873a3312697c38d19092bae01a8aea8367024c0d941b7812606da0dac09303690bf604a82fc81c700a407142238056088a110c02b04410896015822489db00b427645bb812e16ea667c2b3199d34ae04e8d2a9717008c5c545c9813e172227dc03509f513de01a84f689f300d427c44d38046134a023c02f008d172e04f85ca8b8f027c2e345c5813e1712066c01f01990c1e04e830686170274185430d813a0c320e3c09b038d010e0178042839b026c0e64045805e01120e4c09b0391))) (q (q (ReplayFast.packedGroup 6 0x27ac53882491626274a726c4131c75384e6e78dba9627384c5898a6c9bab0bb424c4b139baa031c1be8b129c97221c545888b10d22ebc6e784ba9c27031c1be89b512fa0c4430f8dfd1b520cd40f687cd1c26109c21287c31c2138e60f382969b17109c6c5424993d609241b28a0106c22d042f48e389c93289c6e4c97b1b9137560fc8dc88493187c4f5824914da1ff452d89b512fa17a46ea4249936a25f41248a270826391e3e68bbc849303d44da897d08ba391463d89b50bfe36a422e897d01ea39141668425084e37f470c86851516373c4438baf10ea38442118a01071a102c18883cf0ff2124c0ee82ed0492173c25f803c9c8b36a46fe81ed0f9a384c2138425104e38626b7cd6f0abd390e06480c1175e21fc5548e4190f238fe1088e3d807a09326ecc641189535be6b78dd89c770f446944dd993da37643fd8a6e9c5728a42068a029bb30dfc4dc89811bb135be3fd8d6f1c5627a46b58b410bfe0d8471cc40b1c6f0d640688e338d02177a715cd6f06c21fec1b2837f168227fc205868114ee2fbc1ac4e2790e6222c477889701c603042768e0f8982174a6b7c7fb0622187c707845d1ade389c71585ff1bfa36a419a80c71c66389471182cd084e109470c86851c6d38662ff8e1903662cda166c3110bfe0cd406380c11b5237f4415882d0d0e1a141668e37910e2a2c4528baf1b9e38d60d985b70d850b3616382cd05a209241dd824b02561d7c4508879007938ce3aa8e311c3a009c015824c9c63024404a82509c572d0421384250d0220a43e18e27136225e44438dff136237f46d48e2b175e130c6444e2f823618e2716c2c705a2092a715c64118f638a61e788229c4f1174188861f03f207b40fa8dff0bfe37f47128e231c261f344138427084a2cdc70c81b3018e384459a8b570f961aec3288883110b1fe42e984a3110938462ff8e109c471ffc4b647cd8bfe20b43428687105637f40f683111c4607d40f681f9062219446e7888315161fe43e687d1059a221425183b3065e174a712c7ff1349388e70a8e1b0b9e387e25187f89c3721b443488a3111604ac7114dff8ffe29626b7c98912a227a43ff85ff13c635bc2ff87ff13c625444c483110c3e37fc0f98e131c3e19d43438685104e386c3208dcf0c722a2c08d8e23859a0eea70dcdfd062238542e8832f1c35387e4c489510bfe37fc6fe845d062220b42138425166e38640d980c706660f3c70f88229c43221c5458baf1b9e130c2eb4e1f92a226243208d5f0d75384e2ff8dfd105220ac3438685084a3846443888b15162ebc6e784bb1c2a21a2707c7fb1c22383c512899512ba384c70ec5ff1ba9385606085d0897712ec2e74e0f87a231ec30f87fb1c22104c41583d11c2a1a14343831103f21ffc4b689a51c1d386e1da8b2707653856188882d084e10942098a25132a25742ff8dfd1b522cdc70c8e150365386645288a7110e373c70bcb350d753856063833503f2384e3ff8a1e9c230c4430f898912a2276c20983d1105620b434386851c1f37f419983b5076603045934e0d8182174a705c7bd1441231609588c504fd38263db8a569c0f1edc5114e0585161e3a701c3d11c0306a42334dff83f636f26fec31107b637ee06483329bf3004c00780329bef00e41274b7b96f609326fac89f118209fc1dc8df3814a04aa6f8c0390a1937be3cb8a589bdb07e463d4deb8f7a298a593c2cd164d37a62cf88989bc337845274de78f662cca6f0c9e11bc22b4a6f2c6f31bc71bd45464de186fe26844b4831103f21fe46e683350dda1bbc06480c115521e9c5d74ddf8f6e2a6a6eec7bd1495376e25a85d29bb317fc6ea8dd78ffe29726eac1f91add374e17687f49ba31ffc51e4dcf8caa19445594dcd86fe36a61888da89b971ffc5224dc98ffa296a6e3c7bd1535371626c8b4e9b871fec5214dc18c8636ea1d4c3a9066536fe2dc860b0d7536f63ff89e29b7718045ce4db9882620b26dbc9a912e22ad26dac6f70ff136ce10a8211151936c644388de9b5f19142d9c5b30d7536b66cc89e89b570bec2324da987b2369e0fa83309b4b094412781d10449368e47488de9b4316e4519455f9aca157c3ff8a4514a225f44da8a710c8617a44168427084a104c6cfc5d1018e35da6cec5ab0d7514e629c83b29b3717a42f58a2c9b330bec1bb84649b2f108c1a44d958b4a13da6c8c7610e59157e35383a70abd363617887f49b0f109c2128ab49b071bac3fc4d73824e2a8a639c5b90a152bee01684251052164457d84ec8f07025c04986c08abf157c2058c730f06282c4ac8a0d1412190c2f486770b9e130425e85d1019203043138d910c45253637486eb141e1f5450847838f0636046b98a77129a360c51d494d8cee25326c0ca490cee28f26b9cd810cee35ca6bdc99f0026003c008890a8f071e0c53b8d7b12da292451e83110c861fe42ee8d850d7535ee53b894d1af6360e4b2899d13be290c0fc837f1add253618887f9129a20ea3c1cd871b06296c5248a3d18e2190c18887f90c461e0c2ee4d67898a001c47347838c86173c2b085d1018212a44b685891ace29543ea878314ad359e37a86f11acd361625385830ba2173c06084ff0aca36326c1cd831ae535e637486eb147e1f54520494d8dd21bac4a64c739aca3614639882d1af1364e18887f89b0b35944168a1698e7) (ReplayFast.packedGroup 6 0xf441bb8c96930739644c14eb786fa2e5273fcaf11cfe3ada765c7a513953b263d68d869d8f12a429f4ec584ea1ecc3e2827f118e220c3c789ac9abf025c6af4eb7877207b413f4e498f4a28ba6c5c7a514a9260e0388d8900e209243fd8e490d0211744da897d105a351c414840b084e109450089830f661f0c3de888114c622ac7628a370bfa3adc6c54ec5936e25043b3872d0e5e13c427982370472253c6fc80eb06b13b0e25384ec9b1716e43608d8b03653ade1be88290f863a6475b8c129cf70df45e28e7a9d83104c6ccc3d11b313a8e0d38ab49d3b165c2e34e5d9d4618d24c1c38f10a62802038c98300e239645274781856a1e3a038c98300e225a44d089e11d3a187c3c08427084a397275fc8b504fd3ae648a87b09d571e5c5334ea58d7a1aec0bd8ea49d5317c46c5c5b91826055c36046fb884e10944458af91d3217742ef84d9094e362c39684ed000213f437d86fd0ef93a9e1068b789d47066431e4ea183663a1e44088aa9cf31b042b386bc9c3308e439b4de181a203f26cfc0d5157a1fe425385dc9aef08cc1ab4d618e5a2952639c02d004e31cc4b04ceb842e2cb2593c31119d5260e0388de114a11f2e37786ed0ade2a8a166c31106660ed41d980c1030a2c9a0a5c4250846109c74c8d8b1c9e222c559800515f217843fc85cf0dea12fc2764071829601c44168427084a104c166898912a2277c4f486430bfe367a166c2cd1b82358452186550ca21f2a166c82d059a190c32a865112ca2674521837f0bfe39e2166c82d0826109421382cd148625e44d88a771aed0b362ff87831d4d01c633d86870d0a25944ce89df148617fc0388dcd1d460b3421284131d3222046e788ab1d41052e188861f02961a044168829084e109470c898912a227a432a87c31516227c6e78e870702260a743c829131220b4212842712a21f0c44088ab0bfe104c0d988290f7a20b42138e870ff1260e1ec831118f6260c15083b89c3338641be882d084a109c41486550ca21f2c4bc89b10f863ae2442c7b31d511f2e063860106fa20b4212842710520c446e683350f0607e40f68eab11062d5c3e5888499d70f6c6754e19905220b421284271a8e0c4432a8e1912f226c453b87c31516373c1ec81f5066e03046c585de9d0f177436084a70b722bea70cc82d0826109421385ff1b9a1e0c7438e189d7b3a6475dc56f15653ae65458eb79b52373a75aca8b118209fa758c7c51515391e13f83ba80e31a143438eab084a01c2166c37f1c8e0b320a5cdbb029535861be882d084a109c7588da90c0203d46b04eb383da0cd2758c6011c8a385c7554bc586220f6c5e247cd9d520eca038c0c706fa1a1434383111d5601c43e683349d57031c300837d0622373419a81ed017a00a401380fc82973aac4c4895113d217fc340882d1052109c21284130f662f9c3e1814b13cd3abe43a8ead8076142a755c68114ee1e0c41487b3105a104c21284271d4e25e45f387c314ce052e44388a506221af40d983db02960ee4754c2750f1d3a9e4168413084e37347518d7c9d4b06cc45385b71565391604b80930d850b361bf8e4505993a8e1bf8dfc9d4306cc6af86c29b1b1f146c64e99884e109454545ad8b5a137c2854d7d8d7a1aec0d985691af9365e18b8d969c6b12fc28647af9c2e221c74488a51c6909263d782491d323a7274fc3b50c4220b274eca3b1d37192c5d44e999cb2092274bc7fd12d906060c080a902553a560c3817d01fd3a4e0c5867f15153a4637487410e0d39fe0c18e7e9d1f00444884e8d802225222d9c6570b653a2e05185de9d132acc54586851c2e2cd432b8d7f0d811e163c2827e9cf3104c21284271cf13a1e016802912f217cc2f14e8598f636a4741c1ed15453a0605485de9cf336a45598a8b0d0a39e273fc3111b520ccc43880a51cfb228c0954e7b9b522aca73cc8a715162cd40d986c08f5f09243d78e779cb2294a73ac1b3191d39ce3fe8a5c8f5f09243d78e590f0139c644188c704fd1e0618883dd076620ac3c082750f6639be3c78a4c9cbf032419b4983862237f46f983328f5f09242058427084610942098e5f1cb227844c1837d0f5d39b61068b4a8f5f27dc3fe8a491752190432d865d139228741c789a3126e26844b4879f0f5e29345d788870afe0d641ab8d2f01ce1ab431a8555006208cc0084e6b8c2e1d9c4094e698ffa29224c1c9e10ffa260c5244b218d262c82733c5910bb939964438e638f5a2eba730c69316ad397e72f8e5913c1397e21284270c3e39644b489a1149e39761bf831107ba2ea46e68c7b1bfa0ccc2b781ed01822ebc43f88690ff2227445a86f70256396e13f83b89cb3194c5d44e178d0a385a727c8871c9e2a2a062c0c50201395e26c85069cab17fc4438a8b1b9e17442e784c3097a2ebc05f8abc9ca71534728cb09104502f62ff88871516373c2e880c5017a393e5d784bb15791e1e37786ed1579157e32088228493157c124878714a1386e2e88ad38ad6174a3c3ca5313c21e1c50e83d106ee37b456947878ff61ffc52481f9134225a4188861f149e0dfc6f683cf07b60cd406080c713921e1c416882b1adf164c34a87f90dde1bb470d4b138f6e29323c3ca4f0eaa26844b4840b084e108c21289f7071a124c176824b041a0d740688a770bbe17843fc8693094e1e1a124c55f1ade)) (q (ReplayFast.packedGroup 6 0x26244f5831100e2215437d89dd11ca19d430185b50ffe278c260879713ce34744ef868f0d222a2c3fc85d301821e1a472c9e913ba17dc41487b30f7a3adc4f246fb829627ac03889e90d621bec4a8898913d60c4434a86930d161ffc4f185ed0ff216d454588f30f0e030470a85d309861c0c72f865e8df713f44c483110bda1bec6de48bd8172174a37dc7f90dd21bb42ee882d084e2bea0a5c07111ca052c7798d6f1c8d052e4728d9f00e2117437d8071117a052c5694dff9bfe386e5458e991dc137fe6d48dfd1dbd34763318e5095a719d43458a430cc637fc68e8eab1dee18d24b0c097012a1fd22dac4251dc1052e3ff877d06fe1d6c3ff855f029625822afce3103f226920a5c5f70d261a541bf8dcd0b6a20ac2af8dfd0d2625b4569814a8b6b17dc1bf8dcd0eb61ecc3de87c51bfa16d42afcded17d60f3c2af45b594aa25b45458ab30b6a12fc72b872c92c30dfc1888961133228bc0fc8335018e386a773c17b036d22f645e8a350bd620a43d987bd14c23ade57e8ef89b5b12fc28348bd8ffe1df41bf88290f861ef43d9882d084a109c6a3875b062217b445e85df0bba00a426c84db1ac207e46d68e311c4d394e3c387f89bab3b9c04d809f0d8a1b9a472c8e51de63754723cef5144d37567798eb71de6375477a8a249bab3bcc77a899512ba373441688290f861ffc7758a1e91cb367c18880711baa239453686750d16290c3318dff03f2391c30989d106fa305a728ce530c69391e4d9893f0dba170c72848e58eb6391c47280709ddb0c440608127015d3b9e04d809f0dc923961bf83110eb613f435885ed0ff223940fc87a70dda1bbc7188efb1c4700b401485e091cb0dfc18887f91bfa17b434588e51c4a388c70dc37f1b9a052c70d8e7b8f6e20aa70dc68b0d261a541bf8dcd0eb6052c41587c51c35240e43a803c91cb031c5ce85d3094615ac262865f11ca240a6eac4fd1b3e01c473d897d136a29b41bf875b105a351c414840b084e109450087b30f7a1f0c4458a8b14c621e445c8ee713a600f40e2838d1baa369273dc071074e39ec77689d1038a20b44148be71aaa102c3d98a67071a12643c782d71a65397e18883db1cbd3bee1888da91bfa0cd4778caab175d3bb627e831106fe1d6c41487bd0f8622f64168425084e351c2f687f90bba129c2768afb11de024404a88bd1b4939ee73d837d06221ffc0638bff14b13af63f7824a9cf720b441487c31b5a0df45e28da90bf61ffc5694dad86fa0c447774ad392da26940638b9d15a6361a6cfc0711cf63af442d8d6f9de63bec6cf8dad1b523bc47768b29105628643e28d6e9dd312fc6f8c6490b9d35be4ae8995062217dc34a868b151637f455984bf0ffe174c50f80c11add367e7798d9f1b5b28942098dac9b3f1ac46d48bc51b3e2ca44158eed0f8a26544ae8a190c1e3ba26cfc75b082626544ae8a190072183c6f88d9e9df73bcc77a8a25143220a43d987bd14423be426c85f70bb93be639687ff0ef93bd62098eec9d7b117442a86fb94da28dc37d8ef506fe36a451b89b512fa1a543498ebd10561f145458dfd156612fc2b78c4e9def154c2a685c49deb0dfc6d4875b136a25f435880390c1e2f146f88d9f10561f14774c0c7171205fc44088ab036d37c659a858f0a15367e6c385b50ada37c237dca3714da26d44be845d06221ac44168d4710522f9c21384250f661ef43e18881151622ac6cf8a63136a25f451b8a6d0bee1bec3fc4d9f8eb60dfc18880390c1e2f140db80ff1b3e07b43fc81dd049939ee0388ee91cf6216c75b8ef386fe0ddc5124eb79d6e3bcc415868b0d261a5475b8ef309fa1edc3e28dad0eb63bb44ca895d1c353bce2098a2506fe3734778c41312ba26540a54eed87a236aa75bc37d06221ffc75b80c707a20cd40fc8a1e9cf72154536875b1c8f3bb4594882b0f6e1f1473d89b512fa13f434a868b1c37222c43c803d1516230444f8dcd06fe0c446fe85ed059a1fe45598e1b06220cbc060824d025607747234eef818e2ffa73dc9b512fa1a542fd8a8b1cf630142b58bc29ddb3bb46e6837f1d7b26d44be814b8d260c446fe85ed1d7a38540a54eed86fe2f146e689b512fa1a4c75e8d870bf615b42e74ee99dd220b26d6ca2507a236b2774c41310523ba45138a251ada26544ae87c30ffe287c6e68eeb9bda0f6c3d38d869dd320a43d984250846109c20584fd062221544be89b514da28041bf875b0f7a1f0c5318e99111621e445c8ee713a600f40e28613071a36941768491079e37b41998a5b01721d8c089872f0e5a039c11b84f1129d3b9e4da8e7b0f4e296c3b1872d09b217ec2ee4ee58ca62c5a771c5f117493b863e2882a9d471eb46df87ab175d36fe32c83e1103116ce2dc860b1b7e16cc36086591d453b7e3d38ab29dbb1bd4108871c9cef12bc2b984d09c3b1ea4559407180e239dc70e4edb8f4a297270ec07114e21fec70e4ed98f4e1ea476bc87910fd3b4e20784111519387603889ed137226045298a6f06fe3b4c70e8a5c9dab1aec0bf86c29da701c4768c7ff14e13b3e26d85dc9d9b06bc0ad86bc9d0f1e5c5354983858a093a429c7ed0d811e1674381b484930c4475b41df83be1e12038c98300e209244298a511cd31e947344e7f9106231c1ee83111cfd3b2632d865d1d91325e3d28a4890a727841d38853143a) (ReplayFast.packedGroup 6 0x24846a8893d07ba14e2244c009001600347ce894f1f2619d4698892d107a213c49b8f9f0d4a1a8c69e808d1f2e007c00e800d001600247c684890906043c3664f8d878a0a4c7c64f978012002c0068f97129d3e7e49b8009001600344a7805d1ab234ac7cb8bab078d3e764968d311f2621243ff883d1272110c222830f011a35446c1893c9f2734c47c94f9b88ee1b827ccc0e10bbd3e4e0058009001a210c41d843b109e212449789371e6f39644a74e31827e38c431f4d31925a34c479b4f91827e18ec718c78b079935f601f80fc9a63003400580091f2225241b4830f088a05dc22e805d003e00740308f93125206e4718883f0cea1a84352819d1a62043c1cb89111afa253c3ff89390cde07e47cace29066135f6004800d001624dc4928d2b193e20641578d7c9c6306e41b4830f088a209400f801d001a002c004884f109220cc49b8d31129e3e542ef85dd01a2037c08781a1072e046c4888e31121e04fc4858d2b0c4d38c6492892107ba31ec3fc8ea303da38c27cac1b906d20c3c0bb845d001a002c00486770cfe242c7ca80d1034204fc7cbce59125d3e5649289211df63e541a44f93801a002c0048f9112920da4187844502ee209422e8925124217ec06d8efb06923e4c41f884f109224dc4a78bed0cfe3e56440888711b23a8c2184f938cea34b27c8c445001a002c004884d107e19d4350819d032624dc366801f003a0e6c0874f8f8faa3e363cc893c9e6f24b479b87dd0fc20034004800b122e24f47c5c30f15ed3cde04687db1e6e3e167c2893c9f1310ec7c3c3f707893e16006800b00121e647c1c7ff129d3cde04687db1e6e24f27c0c2dd060d380e2088e029eff109c6794f7d8c8217425a9c7c316a53dee2f685d09ef319dc609415588d605542324f77908e20ea7bac2f319ee1fd27b9c5650ace173a7b8cf6f08ce055c0a985d09edf05740ac85d09edb083402f801d00420afc109821f061224ac49d876b04d9118e3fa84630d853dae3498b1e9ed30c0c1754f678fc202327b2c22d087a0d727b1c40d125d3d860fd83e306613d7e2148cf710553d76149878e9eb710641a34f598ff23d5e38185d29eab173419a4f53866a1c142eb4f51838a1262794cf271e52072a7a7c0d11e9b068c0874f4b8346119a7a4c63912153cf60fc892512421e9c79e8aec9e8f1bb43778aa89e8b017c00e802104de09cc16c83089e8719d461c89429e830bec1254f3f842e092a79ec6ed0dde2a8a4bbc2fb12ed3cee2718c209e7317bc5f64f378f2e24e274ec5311d3a14d279ac76709ed3cce3ea8d389e6338540fd81f31e5f0324796c4c3097a2a8a795c7a512711b364b1891a839b007c00e81b901d2043a0e3c1cd038e1b34794c191107d3c9e0c981ca9e4b085c379834b01be21a264cc4e319313c8e27484eb15193c8633a85dc9e3f17bc5e14f1d895a13ea78dc3c7056a0f3278cc18d0dbd09f616481d904f93c5e17d875b0fe93c561a48efb082e221a789c7f706613c460c981c69e1f112c1e24f0d93460044007894a9e1718e431f81730aea01a2550c1f315413c263778f0786261fe2782c02d15663bfa781c7f906920d1c37980d301ae2a3a780c3dd066503b60ca80ec9dff163c77ec18b15153bee1a482cf06953be626d85e09def02ec18a83329deb1dc40208530955f1bc45574eeb8022004c0184edf838a0462764c37f1bd93b163028b889d831a3c4144dff838a0e3408c4951838a12523c0c781044a37fc4a84eb79ca20eca75ac3dd06222ea43d68eb510592546416895113120f741888ba90f5a3ad632d865d15660ed42da8b29030a2a2a728c1d3054209fa6ffce511bfd3a663a689e29ca325444c48e509bff25444c48dfe9d2f075c0fe4e5b81a22fc2112c781044a386e72d8e570f4a3a5c70d4e7f8f7a258272dce5b1059395e3d28e569cb71e9472b8e971bfd395e3fe89a48c430ae418342258f0218841124e1b8d2a1a4c70d4e518d2637d2310c6210d2a1a4c4d889791c372ea43d687ab0cba2acc70d4e478f32299a310c3dd06220dfc3ad8ba90f5a0cc42da8b270f561e640f6862107663b144154621964e0c441ee882712c22ebc73f88b50c42396a112c781105a391c1bf82251059391e4bc89b11bfd08962128423084e20a45f387bd1c8e3a6c1124e478f861ef46d4842508461d6c5d48b270f561fbc43f8d871172009c6d24e31894e2aa26ffc8290f8637d67648ba89b3f17b42ee422595e207b46d48d9f044a22dc18883dd06662ea45938df49b3f024404a89b11b131d6c127478182961e046c44d3385e611924a0c37917291e060a580710f0234cc3fd885708ba367c3fe8a5b03f226dc4a089b512fa19d434a86930d1629146ff837d13a6071437086650cc201a414e8e1b1cbe3b7a6ffc7fd14b626d44be8dfe9b7b394c5454d9f936a25f435885e70c2a18444e98a370d2a1a4c2da88811156031c1be8dfd036e2e226b7c79713f91e060a587811a671fec68ecec1144d2bee3c68ad3896223ce2ce84f68f03052c03887fb10ae0e9c4168d4710522f9c2058a010f661ef4534838f14c60d5c11c8d330932124c0e18781080d1bee4148be70f7a297a0a5c14b13d626244a889e90df6276c209882d0b6a20ac59487b71b7a23961e88311177a0ecc1da81f303f6061475a46fb829627a44a8892b1316)))) (q (q (ReplayFast.packedGroup 6 0x14243fd8c109f6f0a4c22683cc982300340058009129e052c49883e70a120034005800908be24a430a8fb7073a2444496830f06c61ff460889389f5b19043704b5b9ec63d2c08848a98c962e5a3e5c41504260d1a2b3c3e708c9142649686b108be24a4187814b12620d8c006800b001225245ad86131266159c29c8e830f96105466e846b036a229c45488790a113a0e1878363082e38d607083488f97052c498892d06c60c3c006800b001225242f6845f12522d6c30985670a7224cc49289210f9621dc54584df0bba17842c280df0a0e142c26084bf096e00ec49c8e3506620f9c7c14e35924a24846fdc1f51d051f2e0a58931125a0d8c187800d001600244a485ed08be24a45ad86130ace14e449989251242142443a8879110e137c2ee85e10b0a037c28384bf096e21fc55e83e303e20cc229cc3e51bf514262f68925001a002c004850907ce0f8c4a78ab3097e174c060832f0f9614e22b3c759126514262f683330662030449289210a122af40f681f1007638d2284c925096e136c2e785070a12159c7d6803a9f7b24841a281d1091138d65598f731c693dd60d1811097830d8c2068bc09ec724b4187814b12620d8c006800b0012034407981950692066c2068d21878e243a5adc00d00160024496845f12520c3c0a5893106c6017c02e801f003a2d6c49c87ff129e10241f38d210222034407981950692066c1e38f629a43117c494814b126224b41b1805f00ba00340058009034606ec233840b081a10644878943078e0f140a2869b108620fc17186d7053234840464b5b8296117c4948fb7073e0034005800912921bf44008b5b0bda24b4187814b12620d8c49289211f7a0cc419a8bbd07c60f9406087cb098612f4441887f118e21a47ba84c112653dd6377892d061e052c498836300be007401087971f7e16ac7ba828103c2083410e893b0ed61cbc13682dd06113efe011801d001a002c004852d0a6a13643b58917043a321a3e5c9251242173c3e587069f7b24b41878fbb8e021fe27dbc01f003a002408a8119031e03ca244cef91579117e0a58931125a0d8c006800b001212244a48fb7018e181c7dd845f01b603ea7ddc92d061e052c4988fb986c62b227dbc30f17293ed655e8efe9f6710645824fb1908e20f27d7c0c702012aae1f18f0491e70f9c5ca4489829624c4004800b001a1fec4a783e7125a0c3c1b18b94829700340058009029624fc69587a51272052c3fe893e88f708ec39b414b829624b4011800d00160024010847b12222aac49c84890e721c42244c92d0912250c006800b001211ec4888369061e23cc48b8fa7842e0d2c3de8fa69f5b07d45594fa79052176c39048f3804224b4244894302960034005800908f62444555893900463e9c4a78711061e0da47cf892512421d8c49987ad0c0623cc4158829081610a47d6865b0cba3c14559881715160ccc59a85cd0a0d3eb63d689251242003400580090f3220643d5891f079e0fbc1e383c515660a4c545857f0d1e023409f890a91e712244a1814b001a002c00487b30f6e247c3c6878f052608ec47987369f57190440c4fa9966a16ea7d3c00d00160024488853915570e9c3d28aab119e07e41b4830f08ba0cd41988159055e0fc27d1c875018e00f2555c1f90eaa0da418783350662056422e892512420abc1f888d3110615b438386ef0dda2aaa7cfc42b069206244164f93814a04a223dc47b1f263e8c7cf4fa5902e0cca7d1c92d08f63e4c1b48641061e003400580090c96242c7d28fa312353e960a5801f003a00241cb81c5021e03cc69e813f0c713e8e40b8b949f4310ac06b83489f3f194c49b4f9388f612244a1892d061e24944908023001a002c00480210f4a24e47c989330eb220641f783ed0f561c4443f8765122e1ef43018cbd1c2a2bbc4344f938f4a24e401180210ee21c4223dc92d029600340058009129e11ec7c9891a9f3b031c3038f7c9f270e9c22e8f929f2f19ec41686270816046c1e34f9386d20c3c0638b95066a0aac7c6c0c70c0e249460285d302ba15ac76fc3f110e22342619c7030ff12d6e3a685398ffe24e223dc00d001600241cb8489128614e449b814b07ee24b41b4830f124a017c02e801f003a30cc0878115034606e42f38b5b08f60c0c1e383c5053202343ff81450afe154c49c874d1a26245c37487bd16961c6c34084e91d3f2b742ef4b5b8016002449b814b07ee24b402f805d003a0184010826904e608341a3840b078e0f140a282df0532023412085530ed61f5c39489330b962d6c2d44c3382960fdc4968369061e0024068834908160f1c0ca80f28a73052c1fb801f003a002442a81c5092a043c21c80f2829724b42448943003e0074006800b001224bc18b84230a723a7c4a48edf06d224a45ba8937038a052c49583971866043a0a5c2430296250a76fc00d001600244a4894f12861ffc49c837508460c5c49289211a8e20ac5948349031233dc0698dbc9d3f0024005800d0a7234ae3fd894e8a7324bc244892d0a72250c69583dd08460c5c4928921175220ac6a38b291d3e2c9c1664d31803e007476f4d2b803e00741b0836706d224a449f86cd8c2a3b7a29cc92f1cb224da244c92d001a002c0048d311f263e744a78489081610ec2218445011a1a8c34f890b1a560024005800d129e24bc18b8675124a) (q (ReplayFast.packedGroup 6 0x243fe89490ffe253c49389430f5a2ddc00d8aab041a052c49289211ab2197432d8ab31ece023415f8239122e1d0c3de8b050e423bfc4144f678012003400587ff129e192c4858653126e19044a18eb502961a7431c813f032a24bc1ac838b0f013566005800d00122ddc00d8aab1d6a1ffc4a7814b1752206448783cf1ece0f1c16f808d1a5e04fc7ba49278016003400487ff129e2ddc00d8aab0296249c3cc891f1f1e35640468d2f173a246a6acc009001a002c3ff894f124e2ea44878799123e3ad40a5805d0fb63d244218d5917562d0a7c7c7dd19552dde006800b00121ffc4a78b771286249c5cb4f498fb61a8c421492795563ad4004800b001a1ffc4a7814b0046018401086410ca6192c49b890b0d36210c49386390c6a0b9c2d081950ab20d643ea871104ba08f25bbc05f00ba1ffc22e840915563ad4006800b0012253c4928921004600845cb87ad0f5619743258711175e242c5bb841d0826106c4878887078e0f142bf813f05be0232555ceb5001a002c00487fd12921ffc4a7814b06be0d5c0688f8f128617b42ef86750d023d2449b80ef071a0434083893110b63eb45cb4a7582fa05fc41649279d6a210c493805f00ba003403086390c6a29d42d08aab0ab13e3e006800b00121ff44a48eb502960d5c7c7891706be0344011801d0bda17842ef84d909c619d448e88430f663d24077838d021a0e44498852d122216ac78b4f49801a002c00487fd129217b43ff894f029603a40ca891b018e2e7412286411e913e3e75a814b06be0344006800b00121ff44a487ff129e17b42f084d91f1e1cda7c8c2db06113ad601080230e22102c006800b00121ffc4a7814b124a24845bb801b088210d44a18eb5125d2dde006800b00121ff44a487ff129e0dec1f3846505f624ac3b28771122e24cc006800b00121ff44a486030ffe253c1f3837b08ca0bec495846703460be40a5801f003a3dc427185e101a22ddc4948391021d2dde006800b00121ff44a4860306f61ffc4a789251242031c4798b9d01aa174c189865b16ed3dd648d890b018e09127b6c44b10853d9e004800b001a1ffc4a783cf07ba0f144874f6388a2114c0464f4f86be0e340774f37871a07142484c3b9266007c00e861d0c32138c0e28c3b0bc134f61678d3c9e53076c0e883309a7b0b0c2324bb186361fe25bbc4b715452aae3ed87dd1f220232496c7f308d91f2e0d18bb08a13192c40c42458c9617420a5c509126e09144a1814b12622dbc4964723861e0d8c5bb445f85f616e43fa424582961424004800d0016091448787230f96117c494801f003a2aac088880f021d2aae39180090296017c02e80f31a7a066c7b18fc7107d1f2e02f805d039606440c68fc91e511c8e004800d001609140a589310a1224dc4a4892d0be60d8c3e58f371e9e0c3c49289210a721c8c1a585df0bc23f547498fcb1fa603042e78fbd097e2aac1984723801200340058245121e052c4988509126e252449685f306c61f2c79b840b1e9e3a0c22f8929061e2494490805d003e007406880df068a044439181a30396063464786bd078e2a2c1e78fd11b9d3cde496850908be24a4187814b12620d8c02e801f003a0d240688f3702213d3e496845f12520c3c0a5893106c6007c00e841519ba3bec23580d11ee91f2e4968509126e003400580091292052c498836308be24a41878f6704860e7c7a787cb029624c44968363061e142449b85f31b4e14e47418009001a002c122890f124a24845458e111b9e2acc000820f1ee60d1c1a587230d753d3e2f9801f003a19fc6478f4f17e1369e1f18da69ecf142430c892d029624c41b1830f1ece10547b683469ecf24ac0a58931125a0d8c1878509126e00340058009129214e430c8e83048a243c02f801d00423d9c1a4834701be08347ec8fdb03a20874198893b079e1dac1368923061211341e24fdb8be624944908e110cfe17747918bcd89ca2f341114fd987c60cc4152c2a508c93d9e284861909fa052c498892d06c60c3c49b800d001600244a485f31d06091448789251242102c7ea80df068a1c8c2ee84d91ece245c7918fd78dea1fe27b3c93700460074006800b00c200243b5852f0b561aec321890b1fae1a943518f67011a1cd611787349faf210c3ef85c68e47102c2f989251242017c006800b001219d433b85db1d26242c7e985cf0e4624ec4218f670fc21f5409f829907991c8e49087230dea128c55e472399821c8a7eac14b126224b41b1830f0a1224dc2f985391d062494490834b0bbe178433b8e930cfe227c445812d15f23f347e985cf093e2a3c2764fd3924a1ad46e783e31fa32f2c1984fcb8be624941998fcb0ba13f3606080ae9e6f068c0e58191031a3f325adc3e5035e119a122c2450296017c02e83a7080224c41e8892d081a117c4948363003e00745ad42458a1224dc006800b001209143fd8f36848b052c498892d06c60f4463d840d165a07441068e83061e14e428489370bd22494490801d001a002c00480211292186423282ed054a33741228e11125619fc13685dd0ed613ac48b4fcf8ffe217a7e6c14b126224b41b1800d001600242338bc11a430f3c6904fcb87c6373a7e4c3c71f8f21142044fc5861e0d8c5ea4fc3916207f27e0c653172d3efe187836306913d9e3ef8f669823077445c82228a13) (ReplayFast.packedGroup 6 0x24006800b029600743c0805f12620e4448d892712720c8412180c7185233fc4938f59127133fe0638927127224942e984c3098212f47648875175e00fc0d58100987724944908baf15662aa443b80d51af930a61f181fb06712aae2718888926703441af492f99fe14b2495c0d90d1a177a0fbc2f503ee092a3c0c927127200340058009122207e43a0805f12620c847488eb50f0215b425e8e431d923e3a3c0c927127207e47488339066a0abc1f28355924e24e449281cd8ada12f47648bae80bf1174006800b001200740a5838f12920e3448d892712720e2c48881f90642017c69580c7066a0ce41888f8c80bf0abc011c0c7067100864128780803b34ac00e401f9e9a08f200ec0230642249c49c800d001600244a7892b1286007c0e6891b06aa24bc188801d1dde244200ec9271272052c00e800d00160024010826f0462083402f4355804607340a58b4712be06541aa405f9696245a00fc0231256250c0058009001a007c190814b039a24cc49b8aab00be102c21a892f00e21dac582891680bf01740e4892b001a0024005891b02960d5c02f8c29125d017e02f83f7078a124416f8259060d30a61888071172a09646144aab804624ac4a1814b087e38da495c14b088230e4495819d06b124ce011885506420734493893900160024006814b06aa10fc0de8357092a12641e783f704b224bc6f6891086ab0034004800b1236249c49c80230642052c07780c7168e174c497831118660cd20e6c01f0046052c0e6892b15560d52495c14b088230e44248357107a0b9c7954355926e008c0a589431f8e38da00fc023124e24e40a5801f003a00340058009126634844a484c10b9e0d5449b86191ec6194c494894f022a034472d8e331e850d56493893912661304006800b001234844a483550b9e1904011814b003e00744958c3b038a24ec08780d11cb619d47f3894f1872250c7de890b0296073402e80091fc63fa60a186389fcf008c493893906423f8c49783111f762bc27f1c927029610d4654877c9257249c49c893309820034005800912553d8e493893909822f0a7a6c2e719553d1642c8494927f07e45ff87f715d90d561aa893e92572f0c48d43559266249c49c814b003a0034005800900420d54495826f0462083448b84e3190d0d561aa89329e7b1f1c41544b989721bb43834ec992420c5436cc31315510d5649389390ea6249c49c84c10f52174c06080c91e79008e0118f4d1265008e498800d00160024690894906aa3d14488814b1d92250c01184d90bc23f8c068893b06b213cc7b14023801a002c00489271272008c00e80610a5e14c42d58f170f2e1ecc48f8fe71ec6171c36c883c9fcf052c02f800b011616642ca88430f22112c14b4ec99262003400580091a4225241aa8f4512223b24011801d0a5e16ac78b87b30f7a1cb449d4ec9924e24e40a584d9169e178449d80d109e60d647e58ec89fcb16ac2974ec9925e24c40058009001a0f441aa8d211292249c49c8321003a00842058ec9125609cc17684649ec73d8c0a54fcb82961124223808c9e9b0d54006800b001234844a489310642249c49c814b003a00843a984c11d6a24ac137823104e6245c17686e915da174c063832f12523d347e54fe3924e24e40a585e1190e3f860688b709f7b1a2c2ef4fa3836203ea721c927127212f426181f9124a24840638fa31c860aa41284f8f924e24e40fc892512420cd46d380c71c853ad6493893903f2249449084c115da2fac3fb86ef0dda15bc2e985391b4e3bc21aac321001a002c0048d210e72249c49c893102960d54488877703f20bec3cb897b0496247c487820d06ae1124223808d0fae3e3a1aac321001a002c0048d2112921ce4493814b1d6a245c3ba83551f7a0d5c49389390dd2083438e8b4b0f66250c4218fdf8cea396a1aac00d0012002c75a8917124e24e4498814b00be007c00e802108163e44134820d06aa2d2c4a1844b125e0c441e88b9508ce24a40d18ccc9d6b052c02f801d00423ad27eec65319113f6e3298dba9fab112c41e4fd3883a2ad27e8c6770bbd3f1e7e389369f97052c1ac8fc981a230f2795c5a7011934c632985ce9a57249c7954321864224fe49f8d21924e24e4006800900161e9469543219a62348419089369f7b0d640a5432186c2002c004800d06fe24ac4938939029624944908fc719523ef448b87f7062a0c4c19083230e7a1c1c2e8856f097a195443487a910fd3f1e0a5840b08822d044a14fbd924e24e40a5800d001600246548b51122d3eb61e78f678ca620627a6c14b003e007420583551e9a11a2690c3610296003400580091a4224ec7b38ca91f593d9e7b38361029600340058009081611044a1882b0f663e3c1188fad86fe24427c7c14b06b621f439b4f8589b217827b3c3610296017c00e802112620e144958eb5846232a47c882689a433484698c37b126134864018361001a002c0048c3b0702246a61dcd310c2630ea555c6131a61249e006800b00121ff44a485ed1d6a003400580090ffe253c02e892701122aac48581450c962ea469088189557002c004800d0ffe253c4938f851ece0fbc2a987ad155608344928921004600843d588170e221e3443f8e150e721ecc39389170e3a3dd637986f510d13d9e2a988190c82356631a8b778b4e1e32493c00d0016))) (q (q (ReplayFast.packedGroup 6 0x2acc54587d1200f1c84802c2cf1055400e31a8d7aa0031c1c3fb83349e3b14cc78e85349fff01e445d82209ffb132c162c78d0b4a12ca0f7c4ed11d623bc55e887303de0b141254ffb8c062faa48cc87312313fe634088290bba16442764ff7858a3b827fac8190f560f845d74ff3896e173419c8333055a075418a8aa28bf317e45d24ff18f4a27e27f7c16102893fb618e87f89ae318ac311818302a235c27f5c22f0e5d3f9e1ee83ed085a22fc5d74fe38f3227f27e5c445107d3f1e4248fb58fc2110c41e4f8f931e0044007801312a50b1e4158b2914ea0b1c5454f8d944e285463e8a009ec72ec418c88689e9b1c047894c5f88462a6c62f83469e8717a465948f78a7e23dc451491b930e0044009800f12353cc61878b509e570c3c1b183469e1716dc3288928996706bc32a86bc90730f3c205809d01320fdc23784411326263c5988c7b068e07ac0fc820d04d2262a1dec40b013a026402c80570f2e208c4d783cf173e0ef44c98401062231ec237844103d607e44c7898b19660d1a1dec3bf077a18e441c878e97d3211c5f44efd88ce11b416282f985f22ad2777c49f0bb93ad62f38361048613f4721898707223ad44c74c338dfa027404c8c331dde26ac374873d190e0834136871b12b61ecc3c78bb69ddf0d842f38bb70faa1cbc5a2820d131e0c3c1a3840b1e42210a619c4d9186626ac5db8eeb8faa1cb2619c099013e136429784b5013a1ba439e870703d609b4106871d0f6630ca004c0091e153b260048eea9bf300246fc40838012020a6a0c0091a810206004808080630024018408580120212019c009006500d60048034962b002458a4c9180123242584c00916112aee0048aba80d300240344eb5861e1dac5a889aa9867179c1b087ff134e1ba412184fd1866211c42489a3132e390c4c38391131e396e18787f89c87023c06381b1185204047098877007d30ce3ff89a70dd220f420585e706c2200c4a3808f15fe0c84274861b0722263c1878c40864337542f68b9f013e026c03e807b00fe184c4c380c7173a19045f486e3064235ec33a80d51cb617724cfc99f17d2268c32989b70ca219542f68b9f1d22174c24f8e430bda2e7c4cf8be90ba6268c3288655011e0c5419a8333055601544738c3309893a462e885d30c8213044d38e91133e2fa44d186531a6d2fa604f809b17d13a461228d378ffe26da362c05b00b2015c69b807f00f601f46bd86c50cea179c30e89870bba177c06a8e5b818e13f45cf8c050c9219342e9849f1c8738a44a3808f06660ce418989271acd38de33a85e715f937b60b98167079135f679885d09a431a2c4144d138ed61cca674c2b906112cde0b2814295431ecc39b494385660a5a49cc009127124f61b48c1c9277161477e49398f661ef458a8916926f076411149318d2a107441749298d021aea493c4c3097a2a82492c2cf1f69248657f84e90f97150425547818bc2163c2ef4355842a38b438e435181b2177c0bf80fa8643177c3e580fa839b174c0fc805f097a0cd419c83151ede21a4157887e82970e2c21a8ca8811b30a45d74061801200cc018830f0622254c63a890e80bf07cc189833480bb110400ec38b06b900367b782af175d002e063893e80130074006800b001234842f68948803b249c49c814b001a002c0048321003a1e04494839507220e344a48911126207e43aa805d127a1bac3d1892712721c1c0e680c906aa1fe202ec009001a002c4938939029600743c08929072224440fc838d12620e544a48bbd121e017c49d805d06a23f2c3eb8ce90e6d0176004800d0016249c49c814b003a1e044948391122207e41c68931072a25245de890f00be24ec689805d1a2a0bbc030808c85df1f647ae406182961e04494800d0012002c190801d071a24c41ca8949124e24e41c889110eaa35f44a181f9177a243c492892102ee03a409f835f078e068410683cf034606ec0fb824b067224dc17780c90d022cda02ec009001a002c4938939029600743c08929072224440fc838d12620e544a483210eaa2ef4487805d00c20f1c0a280e906be08347a0406180120034005890b1afa250c1e7868b124e24e4006800b0012052c00e878112520e544a48d7d12860e44488832103f20cc419c80a712160e344988bbd124a2484030882d1052107420d87b30f1a14dc2ab86230c5615fc0ad8d709a2700346be894300c219d468988290f661e342cf85569a2719d4006800b0012052c00e878112520e544a4892712720e4448881f9071a24c41908755177a243c02f893b1a260f3c19c83310fee1c1c72d80c906aa0d7c10681f69a270f141e38293033218cc689808c9afb0024006800b124e24e40a5801d0f0224a41c8891103f20e34498839512920c843aa8bbd121e112c02f893b05f61e5c125891f041a1f5439b835f1086136406886750bc534ae3ea883c99ff06540774c3b8d162f9a3c0c92712720074190814b001a002c00480c70f02006c1c7838b129224440fc833506720c442e882af102e3e323c0c0c7124e24e41908c290f0124fe3ab893e8f03031c493893906421e040fc81cd924e24e4492833506720f940e685d28f030c840638927127233fc19a853903e6174c26184c1097a30ea02fc01d0642249c49c814b001a002c004805f12621e0412183911236031c6148cff066a) (ReplayFast.packedGroup 6 0x131443480a70ba530be4018321136e0ebc32d865d130e17bc4a3808f109e26ec0f78b210c3a13f46178fa90f8a3994819c0d90d2a177a7d4c321136e1ac441486950f5a251c0478e6780aa2acc47f8a8b1f523fdc3fa4e37871632a2617c09d01321ce43a1875b185d23ce19089b711e6261a472c5931ccd21464a3808f083610745454489870e23ca1d7cbfb130d0c86190809b075e027c42889b3108e40d433a86df0bce26ec3ff89a70d261a5442a89970d62251c04788e5079e0dec71b80f50c2640e44cd841b083213047848a8b1116174c44b80c101c6122271bc32110aa265c42889b3108e40d43ff88e501360ebc04f86750dbe179c4d3837b079e251c04789870c3a3bdc0638bc309fa0ce471b8926a02f10645644e379c6e2f3a748c5550c6938de2f38947011e266c309898701aa031c5ce85d30672017c25e892703f22af40ab8877007e0402713c5dd0bbe251c04786e9094e20a441687c50f86061c5458787202e03547134be98eca2a0a362c2fb08d90c865fa90331006027c04d83af0dc619d46ea85e701322fa43ff8ba306421b1471b899b0bbe2e9474880d1135602e43ea8ba1021d40ce3ff89bb1baa179c04f809b075e1b8c33a89a70bba13644a38099011e40cc25a84c10986266c309852f130e0e0406381cd131620a43b587bd135540ce2f385dd09b22fc40688803013602642e98bc30172261c087861313362e944d58b7d17431cdc396825d0ef923961d7807d00f601fc4728d7b174219d481a882297430ebc4dd809f01361b8c345903491cb0ebc4dd81ef10461b2c42a90351746265c47286390c6a155462489930282240414a8c5b078923961d78675134e2edc3bf8855132e251c04787b30b26209c3e28ba10f1e155431c88e5132605048195039928e023c23284671ee20bcc3c25035937640d460743af8cc60eba81bcb45131540d642a8997206a2db44c7503583de179c42a8997128e023c19d882d0836107481a80f50c26266c58f8bf10982222c2e988971d16038a81ac40b0bce200c5f885dd01a2136441487b30f7a26ac39b8231074a0d62819c295120140c670e8a8aa05f1d4c576492d925a1b02816c1a70d7940ae3218d7aa0531fbc234502785521192812c35f04ba0d62811c20d04d9408641c883ca03f05041e54d0587de341419c501d928e023c43f8baf10d222d4189901985020782809c997162e264a807c07d00f601fc329864b13461a6c6bd500d8bee2e92801c6750cee400a804c1410c792e9e04e809b174d338e3258c0497331f545cc4bb990060cec6058bb908ba0e7a5dcc1ef13760cec6058397132e0d8467183e7136e1ffc04f809900fe2ee43ea872d0f1a1014258853509ed338e187809d0136026449e833303d602e41368ce3022130361f383329817026c04c807b2029301e2f685e083df17b40f7488d813a0264118839104e107be0f7899b111a3b3c8078c071ef9223680680d101360264605888c980f40340688099013602e408889871802403a446d01d181a403406890091356404c3b2898b180e1bf44a38be720323acc434888d01561fe280cd009135630348098b1f201a03443b2898b180e40644c79021203e3ace1898eb2a04303444a3809b0132023c06a80dd130e222c08b87c5071a20bc20d8996a03f403406890091356303480987651316301c4a38abd112a407a603c09b0132301a80fc1ef133640244d58c0d20262c7c80c876513161ce48068947011e407c06c803911161f14178882f059e093a80fc98f01a2026c04c898701c6045c0c3817b071a318c4cb5019a01226ac60690130eca262c80680d103de266c4a3809b0132023c06d80e101be261c08880b92032407c7678b1f20362a3280fd00d01a2026404d80db130e044405c901d9efa403a80cc3732031406e21487c5105d406618c8eb2a02740340f7899b2026269a80bc9471ca7037c1a08e52a02703442609012981b40244d58c0d201e20a43d9900f198e1772606d00d01a2190404d80991819404e04d80991816174a806d013201a07bc4cd90091356251c04e8099011e01f403d807f10521a4c3458681201e17846bd89a30c821e2433185cf136e12d425f881910560f3c1578f6f08163c1421487111b0e106c4c78993132e0f145c9896ea02740348049012a02b046408b80b101e5404e3d989ab198e1782806d009135640343b2898b0e7207bc4cd8947011e01f403d807f0bbe3ef42f087811c661a548078d7b1346190433185cf136e12fc27f8819055e3dbc5598d8d151540363c4900f17e12ffe1bf8bfe83df40343c4900f0bbe40244d5900d20261dac4c5809b013203440f78c0786c20e2460341ef81a21e24807809f013602640f78987022222f425a8afd0a5907be06889ab0ed6262c39c8789201e269c27e809f0132016c06d80d901aa263c80a852d09aa177424e89ab128e023c414882d0f661f0c39b820d03dd40563948c2706bd404e8069011813e026402d85330a6a12b426a500f813e026c33a86810dbe268a806d0091356027c04c87630a6614d426c84b5013e026c2ee86750d02268c36f900b8c82173a804cc4520121c4c04f809900fe1ce43a48f1d1335402634089a300f601f403f868b1af6026c33a809f0dbe17b433189b70c821a4c34a8947011e173c25a8c350ba220640ac856d055e)) (q (ReplayFast.packedGroup 6 0x1ef45da89aa94e71fec4db4851931e029c4d186810bd221445f6898690a3029c4d185e9131e10641ce8c0b0c2e266c05389a30d0220bc5d285dd0f6626ac26c87690e5911a63e287f48643055c23341a5928e023c5b540a788d229cc0d289bb014e2e6430a89b3064226dc42889970c26266c5908c25128e023c634865d0eb2398c6ea898f0f5a2ebc4478e65132610d444387c51fee20ac3fa82cf201e17842718503135632a44c5837f049d403e07a809b0132015c06880e3021e0284066446994e606944dd84691fe720b47d4c1870bbd39960478ab3128e361c2da882d0d2a2a2a6eacb21128e023c6ea4e63928e023c1c6898f1bab3274637ca831cc931a60d289bb18d21a4c34a81a51376029c5398c2510a2265c19089b7128e02740478819055e0f3c7b78baf110e2a0c2da898f132610d479b4c69864226dc53981a5137630944a3808f1ed62064414882d0bbe0abc7b787c5030e2ad2539c851132e06944dd85e71baa215c5394c2586421eac4db4851864226dc0538b990bce184c4cd8c0117722142600c3eb111b197440c48519732179c0d289bb064226dc590888d128e023c60087ad1566221c4288ee098030c844db808f1cc52ee632d84bf0b9d2e660d289bb18de29ce0f789b2911b06944dd841d08d220b2391c09b0132015c08c811701620332234c1a50d2a26ea0d2c0a701ea0c844db8c01109e212c4cb89b318d21c8c32e864b0cb6403c0d289ab111a2fc42f0878109b229cc0c5817f08d20bec4c58b990e661cdc3b28c47134d2e661068231131e0dbc1a64469973211a42358fa9108529ce4128321136e1ac45dc86971732241c421840b184922366008c69064226dc053884b13661c8c807865b0cba213c4cb80f50d62023c44687b311ca210c2058a7317721eb443888ab036a11a42358fa987ae0dbc4c9844b131d309619089b70d62023c4528baf036a0fa42344bb9928e023c17cc2f305f129ce20580e102f6263c225899307ae40a2446c1a5135630046348321136e029c42589b301361c8c320809f201e1b7c309899b0c96196c32e884f132e209407a86b1011e1eb45d7887f10e2241c43c88ab14e6177426c84df177203840c3817b131e309417d898b111a1d9411889a71d5f311c39b4c25902e11a25dcc321136e1ac44a3808f036a221c1798b991086205c205846894e71d640c485db0d2e16bc2858f17007506966008c69064226dc053884b1366026c3918641013e403c36f861313361d64325884f132e2094358894709c62e942f0818917721c6c53986f50de6174c28380a30b0a001c0d24a7389c61d642f080d10cb619744a3808f096e29cc4c780df197a2aa47314bb9928e023c47287c10fe129ce03d807d00fe192c6bd900f0cb619743208947011e29cc4c58385102e3fca539c09b01320e440878a7308960d62539c05900b629cc31c47239802029c634884b1366213c4cb8321136e3abc25a872306a630d44d543539772263c04d80990ba202e40888119173203441a98b790bc12ee604d809900fa01ec19d8bb91816174405c8799022226bc06880f30faa178400a84d90e6e097411d4723814e3abc600884b1366213c4cb8321136e1b2c309899b0f3213044d789a7162e30944c989ab0faa210c205844b131e0dbc391898b05f6159a391c7650e461cba757c5cf18d330044258c638bda26ca612cc01109626cc05384b5184a30d604d80990bda30d42e885e1017231560688110984b300442589b30e86029c19089b7128e026c04c808f0bce184c4cd84e3097e12dc2ee85e10ba203440c480a30172043c6128aff0e3e36cc547898b0722263a612c947011e1bd440c87ad15523dbc5d74c01814e03d419089b7128e023c6ea85e70c2a184c4d9899b184a1d643cc8c4f135e12dc2e88c551356138c5d285e10cea06240518c01131e318c3d98721197a085c5478aa90b5e3aba631c6751075315603e807b00fe1f5441d86750d3635ec617cc550c45309619089b7013e026c320900f0dc5300641f8441185d029e05389870bde027c04d8c2518021b8a617c44b2025309661289bb130e17bc19089b7201e2e72612c9870bde0c844db90331642029c4a3809f0136023c5ce87ad0c82197432d8ab30dc62a2c33a88f38f8a20a21d7c1e70799029e19089b7014e31a44d940a7930e029c1c38375132e30bc4c740a7864226dc1d7865b0cba261c2f780a711e6263a541c7c5085220aa479c0db0bc22fb419089b7011e0c3c77d8ac90f5a3c123f8c873034b243434b40a7864226dc4c385ef100601ec03e807f075e192c6bd865b0cba190404f809b011e30bc4cb88f3034a01d403b8b2111ca26ec34d86df0f5a187402a888310fe239c46d80a7102e119419d83110865029e27e87f70bde0bec4c587a50fe230944d380a709b21dc45414c258f4a1e643f889a7135e1c6c3b889ab0faa2d120d2c321136e261c2f78c2f132e200c03d807d00fe0ebc3258d7b0cb61974320809f0136023c7d4869b0dbe187427e87ad156621dc61280d9034a177c07f818b18c600fa612c07b00fa01fc6bd869b104a0c844db86b1128e023c47e8909151616ec34b82f30bba13646128f170fea262c39c874315072a0c4d54c258f660b4c4218465089630927d4c321185e200c42d4023855a008a053c7f7128e1c6c38e84e903b6) (ReplayFast.packedGroup 6 0x2edc05389a30bfe20743c4898f0dfa03e403e807b00ae01fc06880e71fa22fc46bd86750c7218d40a1855512023c3a583c0d115db17cc7e84ad19c721e3a3c4c1a51376040c6328849132e2b44206899308161e244c589b306de0cec1aa82a7130e026c04c807b061e07e449e8335079e02e40878c0901e52b463c4898b034a26ec0818c651092265c4d9836f06aa0a9c4c3809b01320c3c0fc8ad08f1306944dd810318ca21244cb8789041a26cc1b78355054e261c04d8099061e0d2c068810f01722bb23c4c78913260d544d986fd013a026413481eb061e2c1c205895b19ae24f2583c099013a0d5413481eb034a26ec0818c651092265c4d9836f054e261c04d8ad186920344568810e8f1306944dd810318ca21244cb89b306de0d5404e8099186e0c5c1a3820d04d207ac5de4355834a26ec0818c651092265c1538987014e268c04d809906c20d544c98b07131e0c5c206834901a22efc4c583d117820ccc0d780b902221e245cf899a977f090c1cf4b07854e261c1c8897b13150d561b089b3201e06944dd810318ca21244cb82a7130e029c4d18947011e2c1c4c783910896262c0fc82fb0f2e092c4d7820d06be03442f987a717e207342f086750d06030442187d513561ba41aa82111e452c1e19d8361034a26ec0818c651092265c37e830f073e090c29c8b07173e266c808876b177e26aa579caf30a592efe374830f034a26ec0818c651092265c4d9900f0a720a9c4c389470136026404787a70f522bb443f8baf0172030408880d106963c5410e87bf10d2139c38d4b9f9366029c4d185ff201e0a9c04784c10b72143476c803a960f0c3c0d289bb0206319442489971366403c1b08539014e268c2ff833b073e090c153808f0f4e1ea4559887700761e24583899a8f1306944dd810318ca21244cb89b3014e268c75a8c32820726cc3a68c6513661bf407c87891336040c4c581f9173e2efc4c78e2912792efe1538987034a26ec1c68c22973f06944dd8b9f03f2265c5df82fb12f6263c1258993041a112c1af8fdf107d040e153898702060e444c78bbf861e1bf407c8823079e3eec49e4aed814e268c2ff83bd9eb20cd2081c1a513762e7c37e80f9077a040c576499f84520d5a081c1a5137602e41538987014e268c39185ff02060d6c2e8820d0462190c4d5899f190d2bb605c807d013a026402b898f061e0cd40f5827304d21dac548c24112cf005406643bd80fe01f403d80a713460a9c4c3809b0132333408c80d10bce177c7e886751af606944dd86fd01f20ef441f4839881a2f6a3c4c9b3014e268c30485b90dfa03e415381a51376023c2608b9f0a1a1ea441183cf1e9a2bb40fc803b10ee373c2e7460b8c660f1a153cc6517ea06944dd82a7070e31dc4cb42a78c16029c4d182a713561834063873b0f66398c10681a513761bf407c808f0f52384c43b88b70f120f3c41188351092265c0d880fb0202034441c85d106be16e43f986b3131e259c01f4839814e268c30680c7054e26ac0d880fb00be1cec374871b1cc61fd41618f170d82390c110858f09ba2efa3c4c0c717861c1419c460b814e268c30680c70c16383c4cd460b8c1613f405389a3054e183440181a513761bf407c809f01321e5c4d7878d080a14bc3bb82431c86265c42490211045182e05389a3054e183437e80f909b2029c4d1807d00f601fc27d85dd0962400a153c789034a26ec5db87d50efe031c05389a30c02182c4cd8c2501ea1bf4401838110721ce43b5898b03f21e9c8008339182e092c25e82a70fee0c4418a82f10ba2195480e4839814e027c04c805b0e5a13c430d84d50a69182e305878994e626ca305cc650c16265c0d289bb0dfa1e244248c770f2e208c4d788391a55182e0d289bb18ca029c4d185b90c1601f403d807f03621b0c36086750f2e26bc3ea878f1086102c71d8993152240aa612cbb7184a0834623873700fe389e3c68919896213da3e9c9190fa5311e0d28c471375318e2208b8e984b0834713898f014e268c0d289bb18c626cc3068e2d184a03441af840b089611044c98e3b132d38b60d28eaf1375309637e8789034a26ec05389a300fa01ec03f805b09b213c42f18fd10cea35ec31c86350ab21f546124e2781b606944dd820d014e268c63189b30c1a3e147574c63834a26ec3b3872f0faa2e8a58fc685163d07de04e809b071610d424841a598c629cc4d980a7134607dc3408bf1168220a45908e270682061c16983110349389e05389a30d02389c3fc4c6394e6318a687c30f1a1d29ce3d28a7283ef31943fd81f71356214e3de8e6490a30aa4157846c8eab07e471641f7814e268c4d988511cca1ecc37e86810be6404c0fb81b110a507de4cd80a7134617cc34088511cca1ecc3aa808f19663c2c2ee84d90e5a1cdc3b5820d13160e1417d81f7049e2acc43b803ca027029c4d189b30be613f42ee84d90e5a1cdc118877c8eab1ce43aa9036a01f1d344d94e65814e2f744d14e638dd21c72719cfc1136d37562f48e3298d31ba43a08ae0984b24043c7485198ca1fec4c780a718ca1bf407c885113160dac20c845d104a217417d8e2908c9302e20c8f2a973309cc13881e30411240603d80571202005414a8142920301f402c890102820a5a428c98f10a210644d980a7134617fc34081ef0bba20bc30c84d90f66))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c5288bf5175628042fc839317be20f441f835706b21f6c0ce8a7297bf30943fd840b08a61104225880f144e28543ed883b1c7619d44e98ee317bd17e63fd8a63174629445fa8bab14021ff452d89eb0bf211042258a2712f628522fcc7fd0ff6296c5fa8a63174629445d58a010e7620f441f87b30fb617e4619c20d1cc530962288c0897571ff43fd8bab14b5308e222844f144e0f4450a4c1d8fb620ea604c7dd10792eae39d86e9181220fc41d840b0f660ba43ed880f088a113c5138a151756274c4b589eb19aa2d8c51b4c098bd219d42ee84eb09d23022607c39b0929302633a8ee3146e17a439d86e9136a2fb42ef89d315ba335438e89eb06ca07e475e4bf58ffa1fec4dd4bb785d21f9a5d5c363061e2b225d1c7fb14c61ff452d884b17462eac41d82e9176e203c3ed809e97bf335451b4bb790962eac41d87b308161fec3fe8a5b10061114229819b0322113c513807b142a2cc41b18bb71592274a5dbc6e9176e28dc5dfc4e30e7e1c6a5dbccc5175b25ec4f54bab8ff61ff452d86e90d3e067c4078451089a2e9e59887f897471fec42587fd14b620f441f869f0d42203c3ee809e901f015c0088013001e253a2fcc0570cea1fec53187fd06ae0d7c1c9880f101a0e5402189d31a7e17e400b8a3709f62e7e29885330aee13525c0c78d1a712ce60cd8ae495a301041394a7385ce016602b80589377027c52d49b7862e317a4d3c3e7134d089612182248fcb0e045ca436d86da405a3f1c7e301161f924d9c7831d4926ae3fb8f62934f0fbc7f349a38c0e2f0a112c8250449266e3a58ae0932f00b4791499386223c024c7c02b1b65150e2a18ffc9317024c750492b8bde24aa4c3c3771b4d16b62f885ac928f12a46ba49438b4e354249dc6f117bd24063a28f3a90a7025c49d470f805a3bfa2cbc7d50e6d0a8e1c58f6483bf0a8c0ef435585be38e20fbc1e5128503b605a80ec834b1e6452f41038a62165c29a40f980ae00440078013122d029e02b8011001e004c00d409f8f2e29a204ecb81011d026e02b87df15d6016c3994099816a33fa047c057001e004c0088b1480f728043fd89fe80b7015c59c4059802237e202bc0a7134603e44d38b9f01f2269c5db899701f2269c02b898b1a6e029c4d185ff01f2269c02d899b0ee2027404d80990ca6016403d898f061e023c4c3839704e609c40f5820d066a02e46708ccc811f03e44d380c7182e175c03fc1eb096a1c4203dcba913262eac0fb4059814e268c3298ba913262eac5d6405780ae24044db80a71346194c12180f9134e016438884b51911016605389a300b6266c07c89a7013e026402c807f0e1e081c4b7852f00322e8c3c787b309f62f74081405780b6266c07c89a70ec626ac02b88531375015e02b80f9134e016c4cd837f0ec626ac05389a30486200c4cb8947013a026c04c808f00f6263c1d18217061e0d2c1a380d10816061c0d289b710920d5424b8993079e36a420f893d066607b405c80a30222179c0648e111e4626be33f85dc834b03e44d3805b13360dfc3b189ab014e268c4cb805700f6263c187821706960d1c0c38739128e023c3d681a50f562da476e8ae119f601f6792887e80f703e44d3805b133601f403d8763014e268c121808f08820e344c38901136e1e643d68cfb034a1eac4d7899310fe26cc24183c5052a08f41af8c0901dd26ce05389a30c1a03e44d3805b13360dfc3b189ab0e72251c5d3883d079e1ecc77b8edd10d21bcc38d849f178506960538e591345015e07c89a700b6266c3b18243132e027404d807d00b2015c4d9823d14e62b444c78c2303492b464cb8a7301f2269c02d899b06fe1d8c4d58739128e027404d8099011e016402b8217061e0d2c1a380d10816061c2488499079e21241998331136e101c05c80a303ea07b41d3810f0f562da44c38ae119e21bcc5514a7381f2269c02d899b0ec626ac0538243100626ec03887bd1326316c053809d0136124466584989367265c4d98987014e268c48089b70ca630124d9c01500f6029c4d1809d0136026402b80cd021e03440798dd51376110461184911f5a26da391c423165907be1b18c1c80b703e44d387fd00b624044db405b93661c8c0f784fd00b61e644d78a730f662a1c2674a73814e268c5688799135e1d643d687ab014e268c2dc87f519f61d6405389a30b7218240f784b50a0e163c2868947011e220c5d78ab3116621dc5398683110d29ce26c875901f2269c17882c3131600ec1c08a7313561d947754a7381f2251c26e871d0fee1bd40fe8aa9017702ec19a4723814e268c4d98609128e023c4dd8cfb0b721eac3d68759163e29cc5d78687110e11a67fb846883df03e44d38bb703de2efa1a9c68117cd07be05389a3100617c427e80f9134e1ffc4db86190f32194c0f789af182630144dd87d50cea261c1a9883b10861c8c23c8996834b11040d28bdb88960d5a5dfc9ab014e268c2f884fd100603e44d380a713461ffc4db86190ca62e7461a8986976f1ff44d94b9f8ffe38ca568c653183d29ce05389a3163e251c0478c9f0d8220a45598a751d61240607c8c0e8f13005c0a1435590920fdc5d342a787ae25da0d2c4070921040e3ea89ba81f329cc0d289bb02060d543c4898f176e03e403e805906b20d6c41a844b15a103e608181a5137631944d982a7130e) (q (ReplayFast.packedGroup 6 0x444400c84b509aa101426980650a46149488e511f8d02292288ecc6b002a18d431e8699077e29dc8858823019a217423f84790232446e5e19114a233194c52451178dd61c1a556caad149144564e787971395444600c86a32221444e2f485ef1391444631a8545220d443e1878346a21b0c3c563510b9a7226ea884ca590f4a29b2883c70909a944161fd8068a20715dc2674f0386c20da41ad8f8e9bcb3c0c3fc84291bc944065478346a1ff1e9448950fd80d215343c650fb833606541e650f9832a02d407950f794c6192c51f50f580ca019c20350f38e7a398a878c41f08422a2a3e4c2150f921c72853c011214d43be181843d093143b61458792a1d719dc2f985dca1d301043098118a1cf1f544214ff19fe22802872c22b215d438e39687370eca08ea46dc8db086543860a9898aa1bf1e945004d738eca1cba08fc11f1ae543761c28daaa1b727f43cb89f8a1b3101429750d788a61a8442150d583320f3468482b50531434e3cc8a10a1a31eb4867c7ab1b6d43361c6835ca1971e6453150c9808a09a2863c22d06bd431622884530025430e116835ca1770e4485d50c18d3e3dda85fc643147d42f622980eb06bd41563ef9054a177114c85cc0e906b942de51e87971481264e0638a051326289a85ac91321671e5c48f50b194e61cca857c7650e6542b61c58b10a15710d41e350a99612208a853c00f002624d217ac5a7033e0ba400841ab854a0bd412840c583560312852ca6b0f2e2972851c7d90fae317a850c8b110fd427e3cc89e6a13b155481b509b8f32247a84cc00f0069425e43a803ea12b217c41f5093962e0ed4717c6411c5d42463d28a62a11f09c413782b7061142362e286dea1170e2401c80fca11308e4843c45106ad42163ef87e118bd159e42f883a823b1a7408e42a183a20b241508566a1070e5c0e28112a1030b641834dad9ee636b283fc38d168d306e2f986810ca6206460d8b40a0fb192c3144ebb86160af2449c6390c6a04e42a680688acf088c44981fc858f0f9c2b38467172e0aa416381571d75341e1fc8d06a0f7273c1c38a22a0f3274452189ff149e19dc4b14f118dce3c4436e4e138c86384a1dbc3bb076e0c7418f83e107be2a8a6cac72f1b2a1cca83bc0430a593afe2068ebea0eb0a4400850738e6e1cbc3b184f6a0e31f8441e506f8de2364a836c413076541ae11b82290ef541a61fa83f300d1419e3b1809ca0cb0fec1fc8068a0c710d41ab506189c61a2c5155027855e409a152c2ab0549015e52786431485002602b80089d93015c764401180ae0042007c057001d004e02b8012992b015c64a4c9180ae32425c6c05717192c2602b8b089577015c55d4aeb80ae2baa021c0570085011602b804495cb015c572406980ae01a282fd05d14b61fec52c505d8ffe1ff4536505b80ae0f141e3828d027201a282cc331066a1c1c0ac856d10fd415e0fd82af066141562798730a0a7015c02c800f0026004401a8730a0a317dc61e504f85760822746c05700263a32562c0570d461a94562504d957a2acc1898986a09720f4539835ea09327dc10b8a4a9d7f0dbc75f50478dc21b942bc85c4a08b1a042f9865317ba33ec35e8c051c2e20b453a82d31315410e68a808ea083103475f463b80ae0fec1fc83bf00d22aec2a6863a9d1f015c0098e8e9673015c1ad873316721cba81fc167202134260cf8d08a07b005c00a84d500ce082281dc9ab10fd40e620c882ea06f1e4c3c682e3052d40d602b8011001e004c487502b881a40a61b78c40a0430b8414b501d81160a4c2ad45578b3a12c42ab50178cca18e22a8c0190aa20a6208ec0570a9a01a433281330c7102fe5598abd017e047405750138fc2210a808c19519fd403e0cf8fe698b3180c3a98c58a0071d8c397500182720f2a7fec28d0f1d3f9e0cb86389127224c4564fa3830a0eea7c9c3e9204d3e160e286e49d7f0f5c18b8b170f5a2cb41da83b30ade05443cc8baf1a7a076475f4f698082186a7b2c6290c4606147c94f6384ea0af27accc3306bd3cee0cd80b69e47109459e4f01873a343277fc423062e0d3a775c0e501013b6640588050db93af61c78eb5833a067c1ac4eb1845a2e3a056c0ad02513abe115826e9d4b102c24c4ea184721cba732c19f0e5e1cb42d1805a83c7078c7b4820a9c870aec1e24e398d2a20b40c385e49c67155427b4bbf8dd22efa716c5750ab1384e2f486770d7537e63d28a1e9b6728340fc89d89b4f18fc31a81670285367603186729aeb2ea469bc7a5141933fe05a814299c31e945cb8a1e98a31d3c26085fd18a1317e02b800f1d9130d6329864b14752e8e28a851b0af917e63fe87fb14b6298c5d18a510bf231dc51b45f98ff62e8c2fc8a63186a29444028807109a317c5228cd70ffa319452d852b0a6a33842ce84b109f533865138a510c6a190453185e9006e1cec4da897d1b7617446448e1513a60324493804113d60bec1bb825099af332c31f863502ce15e43394ccb8b2a15c42e34c778bd21cec27184c118a13196202863f0c6a059c2bd867298bf1fec3218c5f0cee255c51b85e9191212d46ce852a98bf136433b85e90bb930d640488370cea1fec52885e917de30d2623c22d06ad30de06383791f4530d63fd87fd14b6200c1ac8f3100f52fd60b7840897bf364c50a4bab85c21e3a2fcc7fb14c6) (ReplayFast.packedGroup 6 0x481c885448da2160ad49088b8b077e13448f386350c72148c290885b0aa6153436f8161091a01a480891df06b20a1c3c787b3245148ae1b48381137d48a68a7882b23d21e94913ca0d153627e2908cb8b0d362a7c26886350c72148c290854d0dbe06340b091df1a23484403442b5a2160efc9038c651a22489c0448087033a064c3f5922b245a486442c86750f1e0ad41588497245148b60438b22a45719d4702878f06aa0d7c90e5229a29e20b48ff8db91a6d489e885920718ca34446a18d1b0d59489690f878ea43b48748a792238f7a48865078d4713f5487e3d9921d9052453a8f9cb8b09aa1014032806723e53446632910b240e1dd429085131a221a945c584d5080a019431e878d0fba477a90dcbc313a548665318a5114e2485e3de8bdca42b07fc0f45213810e1fac8f752118fba483e143878ea41b04f4040520b901e43fe00890fea413439c68a8d2b0d4a20cc2cb878f05be023a903cd151716135420280670f26397483a9036a40b4774901c22d06ae0d7c1c8846ea4031f841178736a3ff478c8fec7a5144d47ee502841913dd47e650b8a7123ef0f741dc51f5a0ea1e3a8f9c63d1a92005481b51ef826604f48f78068a3e3065409e835f03ce0202059c635016618f28f7ce05010102ce0cc80b2a3db13a42ee51eb84720d7a8f4ca15084628028f3c5230a421b728f2ca1514c629a450087c71535478e5068413143d134673b84d10af618d28f0ca110826288a8efc00f0285477602c8c5f06bd476e0fc9116a353103450f519da35e20643cf8c80877f1c241df4a878f7a1edc52f43bfa33a0efc54391a8a3b31fec88551a38d3216a2543c4af0f262eac54383c30c7e067c8d151d786d227e28eac28d0f25474e177910a9a231a8c3ed8d10877f0efc3848b8aa3a32eac14691cf8f1e1e4c2a987eaa33b1c248ce51cd8c5a1e342d387eaa3972ea450951c986e62b1a89ac0170aaa44d28e3c66500d147165d490d2a3870c443f251c1942246fe3cc8a14a37b036c4e0447788ee11e437251bb83d2020a7c2c84f1f0946e62f685cea347169c009519da3520efc8d1862d233a067c5c58943002546de69b8a14a36b00448d9c80f001e43fa8d8cd6d07062892675ca151402298c67589eaa35f283458b8a1e992f325c52851ad8e6e23b28d5c5f314a146a61df84b52216198c32087fb234f29dc2e751a5a25629528d1c3bf1716101400b91358c7e059c0cb8142877f1c2489a83bf080a1e4c1e1863ca3431d9c3f551358e1244d41df514d942e0c441995135880a45348ce8d59080a44d28cfc067206d4676174878c877f1c241df519b8026466684d880ea2d72b2c8b58634a32f003c2cf9008a32b29ac51c8b6714c9464e5348a0114c631844f55191966200845088af7141d463e8c08a70a31b1fa40475189a31228527cdc4791f35462e50a8a71231308944f55187942600845375173949629344fb917313c1240650c890114412fe61888bf8a30b0084869518380e2285a8c0c79914d545fe1e887e4a2fb285c51489d514de0c442445177811611528b5c899095e021288dca011a1e274a3c4c3691405133e28984ad09ed11be05a80ee877f10143c4910b077e20143c4840522160efc8b584cf096a45dc21a846f10aa11fc31e8cd321f229dc88d81130a4618628bbc635077e20dc8a6885d0d3245da8bdca3313ce295c00589ce877f0efc411447b8ed211ea8bcd0ff129d45de009800f216945d62028634a2e7085c557516b8f121014205844d0c6a19d48ac515b94fe27fc1b18a248f1310143c4916b22b618d28b8c07122df28448b6c797141911be23c846f104545ae202914d153a44d631e8ccf8026003c66784d4991728b44ab8a4a8f13101431e910b0c6a456c0438443106e208c64581650f121352059c0b3226945a618b8af6a2cf391c53640ed816a03b489a8118a2cb180c5194bad975a289a8b1c4d309ae005c667515d8a4215dc26b51378a2612b42695111946e29a45b38a628e1b0bec50f44cfa222006489b915d0e1a457c8b18011027e067c31b88990a9a0a54267878f0ec61faa8b1c2e522c30a3c0f4515f889a113c008515da26e44442028635033e0044226915c877f0efc31e515d98d6456e33a840b22b320b485251579d56296289bc709226d4556416882b22a71ef488e515194261f944e04bab85d22eaa89bc01909aa10140329136a29f3b6c5385137a26e45360cf81970c6d44de00a9136a297114c2288010a29345240388d36a26b058c0a1476f8e721dbc0388a07142e283c89a8a10a29301c450a514786222d82888c7092221451650a8a6920de298a8a1c79914d905a608a811702d203328a0ca4b141e288471d89cca27f29b453489eb1402298c89ec7b522771bc44cd51398f322932824d04913c1159e2208566a22344440448405002a006426a8065226f050c31e513589c624ea899ca570f8e2952898ca63208b25c45258a611837306c8225127a24e28da897ca710d022942896c7a5223d44763408a4aa22344743fe9110a24f29a44808a62a223447488880190e72135420284d300ce1d9c3b99126a2571e5c52f48ed91da295c3788a54a24f31ac31e83c30416449a894c5e914a5449e0f4820d0ff634e4538912594d22f64531511d8e124472891cc6b0fc616a2890c681149d29e653c8a58a23b))) (q (q (ReplayFast.packedGroup 6 0x356490380128393072428987fb056b1c2488541c98a2607241df860b056a2b2c31a8639112604fc1e082bb1132201441f48998aa6072444c929d24b922662a9808311321e3a15ac5130ff60efc0e492a50e120ad4954460b8a2607241df87fb0c1645ac31a48998fd646843b08e768c170efc0e48cb50e12182c95445139132144c0e483bf220e1c2495391150ae6419495290b51bd245e2954d00922f14a9e2898709077e072444c9107254a3564953900922921e34419882322f14a9e1df81c90c16441a952cc6b0c664a328b5c57320b542d688a8633251a19d41e6828d052601a40b7916b216a465a8b5c917188a24d289bc60b2291445631e83c10f2542d60ce80b69bd31a940a08fb7232d22662898709113207246f483bf216a3c6633a8f189f13036c5e848998392226409c813f1bd200543848513077e12d43bb87750a46149485a86750d461a6c008828f22163e240e580cd240a134687c811109a2268c88a50b5a26e4a926f4c1c90e1245ac6f4900921694a9631a86390ae604e403452a38e720a248ed83c5041a41ac1f9918f150e20ac94a8b19254327f420c8a2297c700c4019836106d20d744a9451383920efc5f18d1505de144c14a8011241304fc1e6451397c6144c38481c9220e19d49048935127220a2883c6350ae6441a904c4052011144e68a83bf2412144c27b529b94ce295c4f389fd03f224f28acc5a30b4e1cda89bc289078a0fe48854be38e1207241df84d509a6101489b806500ce148c292876b2012397431a80cd04164a6c85a929d0cea1a642d3910b0e6e2f8c66483cf07ee072c1cf811921b60c3c8ac8a670fca273a8acd0a521b6456420c929f8f2e287a94ed161046a004294dc6a3216a458439391b0a3b70a240f44911922624448ed891ea533095c175529783f227aa94aca21083227ea949c79914a14a461448068a51f391c6b687990d8b288c36289e6a51b0a541e6528b943e4a263cb8a22a4672f745265193802208cc8b0519194ee296c88c85cea2c3458400851858bee28c28aecc6b010a45263c692070fd531a691989fe856b1c2420241c9856a1fec0e446ab81161aaa4b5c7bd18d1204611c835683931c240e482b509a61dcc8a482b50e12134c3b3877309aa01942028b8b03920efc408896b229e30ac8c84f11a3d2446a4b5c38f1e21204615a870909a61d9c3b9852309aa0194202915d171607241df8c2b0e7220448a7896b232520464088f1186b2404431e496ba30a25aa615d2071ab230aa4b5ca1714ca27b4514896b1405204640883951e2107260e487fb05694a1e52a89e512f62882942c9e3143e25ac4fc4f81944210344fd41c9877e0ad468184b50e121354269806500ce1dcc942884d107e20f487a86a51f02124c24b839b03914a1668192851912325a942cd0324da325c3298bad975a296a246c48d14c5340e4258d02856b1c2415a52838f7a3122940c81907ba2e5c502524b87ba492a629ca6314a2314c51b523587ba48d293fc0e918bd49f640c879919012f5e8c192710f6e2f5c414527b81b6365a93cc187151549de0ab846c9a6329a46988a4ca4eb016462f835c9a97352c5f38a10a4e746148c5513d94de29ac53289ed227a280a938c021142149be05a80309c5738ac50b526d942a194c505526b941e104c5105265833a4992934c4191409499e8908a6ea4cb065431b5223a44620a2931ca651a2228e2930cf4504ca125a6acc5531ab1497e18082bca4bb41d48dd525b8ef6493c92890c924b241ac83a81e8a4b300c4019801c96ef154c5bb52578d02282a92ac37b1451494e119801e9cfb2cc450b8a71140647e473e80a5066543261c5800f045a0a8c18180e721914946927869d242618e2927c5530d3218d28ddc78f14e646ec3f548998c7218f43518898a49b0ecc0c1812aa497281c5058c53141d492602283a104d1491e5f689cca48b2fb44e752439416292c8378a4ca48327843628a1ca47f0aa43fa523d9786272291dc5ed0bde274291cca210d8a279291bc3b9076a0b2c13f4d1189c61c8209bc00f026e344291ac3e7140948ce4f989fb16ce27f2918c267021d39f63d6881907720ecc2b7842110e239f2685c1651a1548be12c84909abb0f743cc8d5ca45b08cc1af5229949a2abc525522580c604dc0418296a43b1e0c4d052119416268450e904113ed47fe2498497072e32c28b9cf6722e547ce2e9815b0b9d1c3638689e2a3cf0c5c4ff51b1811e355c58a42b597160ad40448e5d11321534883517581be265a8b8c8292299134626889fe856b45c415a40b1816200c28b8cb8b080a47cc31a42b597160efc8ba82b50d361a6444c863d22e2133e2678776a2e319d426a8ccf00ca40448f58521a14a352c8b742b5971645d433a83bf056a1ddc202863d0a423c6637d90a48a431a8c267d205099d134679c89d0899f2cc4186c8ed0ff10ad615a84d30ed645c215ac2b5171645d433a83bf0d46226431e80b3099e12d426a84d3199e0194033855d0a4614943b58fc70fc2404418681cb1aae044414d82eb047246c453b8aad0f0613445e189ca89a31e5c4ba89e7139e031c0e6448d8ca6292a15ac2b51716123434e84d10c72148c2908f18891b442c15a9211077e123433a869923ce1ddc8da922505be48745c7914f105a47fc6dc91b6a40f1e341718792a3cf) (ReplayFast.packedGroup 6 0x154c14a82030f1e224c03487eb175637b2267c14123b62b2c31f91d1175615342a980692532003a0b6c0b3058a0214041915d122e1fac2a687bd0f1e20ac146896f0816224c0348e4304c619040b9816d172e3d1400d425d8782097453187bd1056102c8ed894f058b1554259878d0b4a452212ec3c1058a09721e0cc6b052a07a42a9878f05ce1faa162c14123b62b2c31f840b175619042a9882b001e2e5c21c8e0a84bb09742a982c5010909768a485550102020c48b91bb0f7a0a344498bdd1c863c32113d18f150e449462d91670e1609742678771150e1f8c0598739226204e409f80691d920f041e281e9079e083411380110a8a18d432085790b52136440c872114c50f0609c80690aba04fc54387e30e720a3c1e081e7002215fc2a286350c82390c2bc8d491cee16a426c882b03161ebc531893b14d11ebe5438739105621648e68819172e2e3c93083ef07da3f8c658842901ea36dc49d89ad0f5d3b2609c806923b63b241e283cf1e6e298c534894f0a9212cc26c8c209e6f3cdc48e891716ce247a79bc5491e6d3b2609c806905320f0404182d70a9218d425986411c8613648ff91cd14c60a166108a6884bb133c3b8820525463c6c0a0813f050a0f3c1f98ec904ba00cc8888a87245208b493a854f1e6f3eac31a4ec9950e4444914902506ae0e4407742859e3604fc0a08739078a0a14158911122ca409476480310a9e18d43208d9d08de3cdc8e65165827e05045438829150e20ac0c589610f3225d452f9165123e27f424e8013150632f42bf854f111618d443486411c2948a641587992541476e0a08acb1e360f1c31f8e4302e615d433944cf899e449633a86fa899f44942679193827e44c678d928ea24b2a1c62d44cf8e161bf42679166a2470fcc66491da899f1dec54380b30e72316c267928f027201a489281cf224600448b0919310520afc106913f1ad620ac0c58693034a1c845ec871d005a26b44f389fd0fee3c944455123950e16f42a2857d2246390c26c9131127648ca892ca8718b64a3c9149124a51f00241e35229857e13f454381410272020c034849d0aba152431a84b30c82390c26c890122621314470893b0df620ac4d689751d262932892d2a905322d62267c739150e316c3bd87e30166019c03192ab050a133c1e2885b079e0ae4175820d224a1dec39c928f239a3d9c0d1864124524ab637185270dc14aae5438c5b1e360504954828903d200441e2820d079e0fcc42d9125251e47347b381a30c8218d42ca86e324514aa611e8a9701f2004c62f8e8f123e0d7c378899b1f1d2a5e54b8084a533066c94c52a7801e3a3294cc171016d49767218892a38f0d7c4a94cdb9756336a721c661238d081e7218206a19b10d4866516b87da2062108c1ed062608440f0510d8a9e004a6cec0671b3939de2ff916a999f0aec204476f86e64432355c761221502ce15a8ccf016615ec73b44d5802604fc31f43bf841e384215ac3bf0ff602cc15a83bf8e121aac1df876f09aa340c632476f8e1202cc32084b52372442226ac0b30af61c2426a86ab18ca1994202863f002e1dbc0a180892292442a3b7c0b30af61c243558c650cca01a4202876ea45f0f9c5124bd797ae08f26a6cd4d1c5548068dc8e8ca39b1e648d4cb9714450e8e24b8493038a0e8a8d3d1b914cd3c9e58c872109c628ca78cc6e916c539de3b0876709ad0f2683483c88d57333c3fd86aa9bd3281c5d28a0e8d571aac35286a3016618b42bd870909aa37a4009476fa3aa442a355cccf0ff6333c059857b077e1c2473b86ab09aa135c33980190ece018c8e682991bda1dba73bc709016618b45c588331bd3481c8854d498df6294c60f8a38999f02cc6f482b58cc60ad25ebc2df25312b7e1fc8ade920346e48b347af92ea29344fe8cf50f5d0ad632084b5234d02ce05987fb05691dbe885876109921dba419c6990d3a004a302c9011445149632989f68a43194c52644d1878a0b5c24944cfa0d2497403444af8bd617bc4e241c9945e18144e540b3839212bc059863484bf0e2c9178b8e8167072425684af002e0efc25a867504be0ad431e8e5d0a2602cc6a48b3702c2208c38491630a46149429086a31066333c267873704721342290ce5d0c7a458c2908f190ed62f5a290c6750d324294290876b17ce49c2290c777240a148215ac1c9095e144c15a4b7da352283212fc1c9095e18f409c8de9002e033438485131cba19d425683bf096a097c351869b00262df43f08fc724021cdc793877d0472148c29284d096fb1dd43bb84c700d20fe417f8823106639da12fc1c9095e18f46f487090a2639742568019077e12d49538067098e1dd495483f716fa04e47938017019a1df43ba86750d5a18648ac823104be13425bec1c9095a12bc28992a70e12131c3ba86750efa397434c8013045e42945be8736a5530f1414c82df05c61cda953c1c9095e18f409c8de90e12144c72e8675095a127400c83bf096a01a426b829d07f213f441183c5050a004c2bf85a70d3229dc2e7885d214a455c37d87130ed61cdc11d921d17e203442ee907f09da48f46e788eaa54b48043be529985b20af28ffc85923fd497e1f9925d850a497a8d0c9ff083228928b5c6031459441e5198a5f22ca2e9273bc28525320af26f4c7091001226615883c48c170a141e245139cba)) (q (ReplayFast.packedGroup 6 0x4640b180630f1e1e4c80b85a10fd6047417a8d7720293e9e0f58aa7185635643c7854d0f661fac0348cdb17560a740ff83570106456c59880a112c232944ac8a0f13de1ba482c8707097a32f443443f9a34203ac3ba87770e722aec331829d259a4b5c1fc82b925b20e449698fa6a5b3010496c8268a5b70dec51052d9a5a639b45108c49141d4b5e96691a10cc62aec14e80eb0eea1ddc020873925a24b4c96a925b057a4b5c13483911f4f25846528959141e282c50289ef1cc6106465e9039043e3e9a96bd1a101660b1433180eb0eee1ce4106803305be090407390250816398c88e882ea5ab248c17f878f0f2616843f552d38f66382c3de878f141e09d4836c3d1062241b2968cabb0cce474488252cf88260f441888884a59b46843318abb053a03ac3bb873912b6095c13182bb0f1e1e4c3d985a10c621fac1e582bf17560d5c652896112b2283c5058a0513de106465e90391f4f2d4c7d352cb8b863f4a3e3c7c719714b2695089169e8b01e46af88cd1e894b1e2f98a4aa58b294430689d2a5870ca438352c18b561fd28cbd19722f14afe21e9202a57b0154482865e9fff20ac3fc82cf03b63ffa95dc95b04d142468488a54a507289c9418a14a573270494189c2a56f19842e186dca56b0c7c18e8aa8a567000418e81d307660ee4208812aa003400409c92b185c20f1a957ca1317a627fa955cbab09314aa60098f0ca54741a421b849684fb09f429e529987a20dec23252958622282a947c6811459316604b809109c6142a2c3c5910b0e3162939c28d203e496c4a452638f662d8a84ec019213949865d48a0aa4b707fc14582bca4530e5c0e2849aa4272ea448751ff941e2c5c51051f9940e2c5c50c51e58a9a31aa8e7c65312953cee8ed8f3b001d47362a6879295af2b5c3c851a181d620028cbcc6b196a1534834518f858e3f2620d8fc8a2fb1f3c275871aa2cb10dc21c92a6a27b00f4128513ba0d2416a89bc31f132d449e049809508d544960078e8ea20b416c6839104a19348742ff89a0a16b341c55d432187d60c8440c506b805a00ac38f504586fe157a7f0cabb11253f4e2a6857c911b0fbc4464fc998023f4a5e4c65d17913e9e3438e5497933dbc40c47c78f8e43cc49d8f3d1792163c20d818b00f222ec11081db0ff13c965088e7d87ee208a738c4350789097e0d28a6281d71ffc075416d93ae43744f841518d3a18e2075c0eb1ce21dc412f8a7102da285c532898113721ce48c783110f5a2ea43d58e7d1e4a1ecc3e087bf0f1e09d48fc8e8d0306054455a4f259472299453785f724c63f8461e4e7d87160e448be4e7181d605b453289ed14e2285c537898113720c441bf83dd19ff0ccc06480c10f562bbc742425f81d629c40b68a1714ca097c1218a03062e29bc4c0878907ba0ccc49e87ad018221843fc425f82da03ac537861f227a1dfc12f45078cba196c5d7425f942e29c450189ed06e61eb45328317158e107c4dc8ba907ba2bc459387ab03da39c473e40eb8a0e3c943b88a61056a29b40b68a130f7a3e9c12f8fc910563124414840b144a19d493382c50e160d5c812906b19fe49642a980eb21913f264d8897906c20e2c5128413058d3e9e2838a610f7a05b45098a9b13fd3c96283816d0042284a756c0e7006137ae379871a9b0f283c4ec8a11227627ba283c16d04be141c3b8918b00421ce43b88d87056a264450787bd105219d43d6882b08160b145ee85ed141608cc1ab835f01a2178467f854d0aa637ac320865d24a2317c15f865b1e0937ae9408bfb071a270267fd149185618fc044866519fd08ce00f8ec90466473a6c3cb311ad6008450789d91f4e27ba283c25f02da0ad43bd85071b0e1c2c162833b0ef6090c39c8deb0816104c7568f250f66382c3c68ba90a9a1ef4320925b20893c96121833b1d5a37ac20588290cea2ea432086351ab218e42a6921324093ab64be89b514c628dc3de8e611e4937ae1888dea9b0f281c50787bd0c0620ac2058fc92049141e3bd824304be05b439c8507166237ac8f48423084a25544c689fb13e61eb43de83dd1752180c3f2865d105215bc6c3887f1e0a2cd443c8eac9bd720ac6f583dd1109141e0b68b310ef6090c39c8959132228545038a0f13de1ef41b488290f5a32f44158a831f3e106430185070cba196c4418ab3119a214c7a2c2fd0fe9141e3d687bd1c2a20641f787ab1c9e21fc7828b3510d21c6c2518506988717dc2718c431879097e0b692731e8a47043b88a87105219d44158c490816409489386051752190431c9011016a065459b816104bd3d168e08a8723ca2a6c7f14f3786d227ca442c3b3110a20aa792c4e310562d8c3908425084e1bd47ff4ec983ce007a746c3dd06220eca6f6c6f51e49260e10a89829a93062c4c74b77a0d242aa599c82d10521ef494a4917950e20aa3d7d1a114dd1dbe2678a368c5b12cc04144cf8ca628b212ed1971595089e7c780f91d1a1dbc747416d8ffe02cc113862d02da0b1449a84cf16ee09745d5819f214d18b66358295078215342a9878f040601a43f5813917564a320b6c22702da2ddc12e8bab033e03e42d4c7bd166509765bb91490aaa18b42a690b5226d05b611380b304ba0b14267816d129e45745318295040615343de889300d220ac2058dec82db02cc113825d058a133c8ae816d0a9a) (ReplayFast.packedGroup 6 0x29848d080eb0eea217451282cd04ad05ae00480b314c21ba48d080eb0eee05ac49786da82d7002453091a1144a4b440b540bda342198c0048a610dd203ac3ba80b325960b146ac9251254e2eac88286da811b0dbc20b8c40801300248d080eb0eee090c39c808d11da2dcc89583f90f2e2d2c83589cf149a0e044a580c700be2a1c4b086fb122e2c7c3598687059e48fc05e43f9978a0f3c1fc83f70f2e24964e791c314210fe6543896120d62d3c5a583f907023ca477b89a3097a1bec4928916978b208c42a8797139e2d2c303917d206625d44d68a8725920cec7ff4b73811a0024320894b980a1f1e3cb89ce87f3270c3e389ce811b02cc00491a101d61dd404689cd0702252c2fd8ca507f2292c4b889a9178a283c18887f90dde2dca652d2cb17862f1450783111b261c0c60b4bc5a0ca416c5d5900f1ab203e25b9c38106223dfc2da8bc5163e1f9460b82ab1c21252e7ce89cc811b02cc075877516e60fe439c80eb0eea1ddc12191a1001202cc5b9808d0dd22c2441182c52476215459187bd169e2d2c4b0894b1b26270414880c70d0237541a8805f105e0354167899696473564584905b08722c8a046c08d07f315341fc8fd2811b023442e8823079e41943de92b92386282c3408ca4811b1ba491d906b011a0f3c83292b90f7a2d2c4b091c3140a4544498917d179f0c3c7ff408d8dd241ac1628d5924a213ec36592b90f7a2d3c4b083811052364c2c78a05206a24c45fd8bc30bb6031c15f88870ad62f3c04646cb858a49446ac882320b6336c8e8801104ba3f8401786cb0d9e14b2591cb091046416c66d847900b64744008825d005e2c8a652c9c10522031c8b84b738012468432086630f7a20a45fd868113912bce66585c70b361e32148c38113810986146901e801309840048eaa82c70b7c0f382408013098453086e9001203ac3bb87752342058c02080b30522149c6c98a1307ee24bc7e9840120b6154c8b2492f87ee2aec18282c524e50a46890829114ee177426c852d1996100436dcd93142510068048c6b058a2522148d121149e190453b85dd09b214b42d5892884c303ac3bb877523420024130912b02c6292c22e80f50802179c2938523223a177c14880d1072e3f4c5848d590db648841ad8d2f00b6409236dd05b19b610e407c440182c6292c1cb8041223a4b1c15a85df01a2177408b84d9034624ba148c64115760a7436d426184c21ef437480eb0eee1dd48d0800902c61ce44b08b4b169e08343cb8a4d0d0237548be84e9105e034456e840b003a27f2130c0eb0eee1dd48d0800902c6010414885e70a4e148c1308b090cce3f4a130cb4b041a1ba42008fd31ab2208c39c8b4b041a2d3c374906b0f7a25841cb845d0486252c5798069029206fc591826112b641d4134817702660bb431c87f50cea16c43d4882f059e3d12130c1e90f1e09843f582e909212c8e1048269060611f43f5910516452bce3de839708ba03d414e830504d2256c3c787eb09d61b6c3408dd5057e373c93c882e929745542058d93220a282a200c39708ba03d43208abb053a0c1492d826912b62a9c20086db8d0237547bd86bd02a626ca200c94b203e364c5054291852203ac3bb8775234200240b18041016630ac6658dc50a590a4607587770eea46840048163072e01043338abb060a2d2c148820d1996171c134859b12b61e421fcc5bd2291058e1cb80410cc621540e2861317064ab434c869d202a43bc62f400980123aac004912b02c603ac3bb800911da4a241218a870e7243cc01589610f8e2a1c52686811baa20bc068840b204a4a8217ac7971421058e004912b01d61dd430981630eee0024543804123421e5c51182911892170c8328a1082c703ac3bb877523420024476816310ba208c3208abb053a44ac121804125122a1c39c90f30056258417a85e70f8e29343408929126232cc417841b1abd0bd614887970b5629342ff892882c746843318009104644ac07587770eea184c8d0866300820a4436d86cf0c72334c08c8111072243e2004d1a101d61dd40048a61144a058c166c2cd02d71ef40b542cd81664194333854d23ca3f4c8048519096625220b1c009144a058c42e825794c21ef451291a110464b440b5cc491425058e8d0866301d61dd405992cb058a493c92892a719b64b3c509400984ae058c1e783f901d61dd43bb80412342187c6ac8c2b0a9a419416682f51cda2bcc200816b02ca05bc0048ccd033a1ab2579c2bb057209a217ac7bd072232945028a0b13de1a0481c425781d61dd43098163079e0fe43bb804123421ce430f80b32596419416687bd05ea10040e0816f023204441c880d1194a281412b89ee859b26a44b88a2124d6283c1bd831106660324624882d16520b3217ac7bd0dd20ae415d896116962d3c10682690722329450289ef22fa13a420c8add18b9058e1fc91a102c621744114257883231720b1c3f901d61dd43bb816304ad0a4639c86e90f7a0ad4579425784ae07040328613008202cc162924f24a20bd4148839116e628849678a0e96e71ef4542cca5140a2dcc4f74291822e046462f80cb01620a448dd42f580ca400482d8c5f150a116212bc0b3058a493c615854d00d2494496a82bd04ea0a34143903520da029a0b1c0eb0eee0fe43ba861300821ce44ad825704c63e9c03182090382)))) (q (q (ReplayFast.packedGroup 6 0x5ac61e91fe933718fc876920c92771114940428b802629cc62f903501f23b5400780111e060c4419988dd004a1fe406080c90dea1bcc3d687ab154508fe0049221031e20ec421878d0f1e213c5d5854d0aaa09d411f8a15101e0a2c18891ef044e066c611915b1c0a0ccc5448080847f0024421840b047e47bc113819b0c7238143208081016e02e47bd423f9d1a40d2113ce43023a18d20c7c18f258e45120c7c2270f6600c415a80090e721f6c3ee818f0ee21c2c66b8a77127613ec563823f12fa26d45318a1514a2203c4f5817718820dfc5988a0119d6085c4cd841f0696037c749423f94ee1f743ed87b30ede310411f8d870c8218d431c878b027a49426c3cd6b1662498440c89611bd20abc3d58ba900fb25644ec89ef1dba1fe47b7807c9883114c6979094958f186c83b493b9d22367484e476f802647e20c7c22700121f743ed87390ef6090c73b818f1276298c4078a37140230f42298d86831f0ad411380090fb61f743bd84f912e61ce42e487b323f22b1c0c786410ede123431a86391fa6138c3c58133027a1c840348081041a48520c7c7391cee371440c9261079e31cc0c78de924962ea46204de99cb2283a620cb311cee281c6f489ef096e19fc1b48c431881063e2228c6304b2063a6c3c0d120492b1e42f9281107e19047f34227844e00242b38a011b0e27ac1b98a63042e285418b8a51136a25f456385ed0842107c1a580df0ff23a4e37986f5157a265c74985dc9b0f089c0048567140200c439c82430ee224ee51b8a6309c629442dc8609136a25f460380e101b6037c629850b127612dc01d867f151e21d438f86f51551089e004856700621ce495c8771044e361c1ee91729b0f361c50787b51421089e01892b90ee2002468d883b1086217c2228226a5734ae4963d1c50f32148295cc2b50012346c27c89731076210c5d5885f088a47e2950d1f5026e020a8fcc011001e473c90945678ace210a018c009006247e45318a5b0dd220ec8158bc522414a262229273a06a03e40098011001e3e3c4899265862e2d4287fc83f05d243fa5e2c83f05d22f12928c1e9010148863ed8d1aa1ff431422990fea3f30024018883f10760ba4815912b088a065c8fc8638a12f13a456e502b8fb6442a018c03114b6298c486c6e917bd0f8618b902a8517435c228880e8063362c885800907c2213c84b8777244220d43ee86b1104a187c9288031134a287c8d787ad1802196c2f6864100aa3a4448690ff02ee40940688bf104c71e0434b40318fba1ecc39c86e91cc60ad438d820d09b225cc87f8357204a42f4131803103d21e2c1458e4324c949463d289a5141a287c75f89f8a44300241f0884f212e4882912c1910336045a910c8430f4a26945068a1f235e3afc32089f91d22435c22890fea3f319043d291ae87c30f84885514d96622bda1f0c85f212e1ddc0048739229a1ecc3ee883507c225f44da8a6314b6285440786e91cc61e9c0bb871b041a2e3c5008317197a087c27584e915162b748f2c7a9017d0f863ba914d0f66362c69b83e123231e9488c43e189fa1ce440c83e107be1e944d291910f5621fc47184c50946127c38d519d8c8235d28a6c85f212e00248ce90970012453442151df8102100c0ffc1ff03d2096492d51a18c7e43b409e894ea33b210c8b8c443088a203a8b2c3050921063e1c58491031e0d628a6c85f08861114895c01321ff003c87f5097a12e442a890ca1517a6280284bc55300121f6c3c6506d889e476c0404227881611042218226a0b312348ff50178c721b8c7ffc18d02c2477a7d3c65325013e760c487f09e8b15d431f4ed587ba40d2743c385177a37347018dfd03da38423e6c3d70f9937164d48c59133135de00880131225089e0078226985730ac5174ca58e3e0d0c3fc45218a4229a2615cba514a92f965f28f18979f114441e4bc588a6203a5b9c5cd0e0d1e7e8ce91190f3e1482591cd530105252e912814292772e9453145138aaa144a00dc00f0035241622286a510810b363528fe68037253c487801b239e2c5a0b5d1f9146d03ae5549096817b0c4450b4009801203ac85280b3017a03ac00491a10eee0b340b58905142d24d62938118920b2414532492f8e0a174a166ca650cce2aec584830524b60b344828a16924326cc2ef49178f821fb476a8a8a920b0c445a88a5c859b0a341308aa7126902f600480bd01d6297453791a110ba3a1c514873924aa0b32365c0c1124d0b36532877f14a6297437489811372187c2ff82cd10460f3c615854d20ca285c8a683111bfa2ef40609057124e07cc3d3865f975e23c44908aa8859b26044dc864125a2385450b8dfd177a0b1649385ce817b03ac0048a5d23421dd405e82cd1d0d02f6075800914ba3a1c00480eb14de46843ba8a2924aa1ac452e89811372205430f80bd142e0c441e88bbd1bfa415c8a680c1124e1e9c02a89050cbe46e212bc17b036905ae16282571855002607587770eea4684004816b080329543de83f9a23e20a20b5ca550f7a25b44d282430e7205ac4768a57105224ec5578f3d0b1e062c5e78af682d705ac50f82cd90aa198c05992cb215105ae52a87bd1892283405ec66301664b2c83286cb058a356427d400980123aac05e80b30012298437491a101d61ddc0b586db0802155420082578a9a2c8a05ec0bd0012) (q (ReplayFast.packedGroup 6 0x2e5452d8a3718a6212c5f24b959cee2cc454f80310e721e945068a2f13f2138c1ee8c2114ae30dc50f83631db2340c425882110761f7422a8191208e18545ca89ca9cef2a7c0188ac71cee212c41d901120562f12808cd39244243fa764c7b31d92114c22887a5145e138c6108a570fb643148a58fff801e244a73bce770ee63b645d6cbad142939de39c8e771db31e9488c91ae953f00c47b187730e722a7c8858d771db246747494ed99db2493c2e24a9f80623d8c3b98739153d3f9e3d28a5d1daa489a7e9c7a51b0f361c52e4fcb9aee18e492785c5202e021c95f4f63a31634dc78cc0211db53c363de8a709dab1ef452e4ec994b63c6451b4e9394b628dc53887bd1e313a3e5fd89d2953f2a7c73bcc5314b52a7e54f8eda9cbf2fec4ea4e55860e126271dd285141938be9138a5c9c0b2a1c3da8a6a9bd3130451c4d878f7a35f65068c49143d35de2a686610c6935765d5845698a729442f48a370982314a67fc84d107e20ec3ed9170986f213441f883b088611143ed8b61801e35da563c84d17092a7e6cd87a5153e28ba561d287141d2a7e88f8ba4920b44cc52e42c59416292c8b489f683ff08fc4824031806207fc53382c52285100e31a903f0c7d0dc606d837106950b163ff82c4857b081415e41ff858a1ffc00484030c6a18e454f8e9103fe00c45368b610fba4a9c15a8a4f1293194c8e5440380621904101d1cb14d907fe162803100122b1c3ed87dd254e2b0c74886390c6a04f4099854d0f1625240348203080607fc75d4ac78062002461b8ac3806229b43208a13162e2892162c03114b23aac1628ac3006200243ed87dd254e11145638ceb909220fa162c031058a455a549ce91241a18e2162c031158600245638a610eee284c51283d1062229643ee87db254e05dc3d986e913621ce41628e910c72403c09e81951292073c81289ff22b6103461e8d33132e1c6a162ca13144a0f441888a59136225e4320866314ee2a4c4ff915b081a30f41624a938fba1f6c95384531525335e2068e3a958700c452c8ac31d55310606486ca987b037c1a44ac3806200245618c379d222a7c31c863516c315348f792a1254d0b162e881ef01920b12561cac715860022563c031221101f62218445254d00c601887ff00f92ade5de8a229547282c5028c3713812a262d0855892972b244e7493b9eee198c42386350b422edc41f407d80fa23b46c9916e918b288c1b789fc904302248bb418f88a2210a03ec03100fa1ffc3bb4137814e2ef481a407d80621ffc01880090eea01f44238663255a3ddc3ed87dd1ffe18e203ec03100121ce409b87b30fb61f7403e8849187229dc598883f08161114539800f0022004c62f80f91e1a40d47c78f0311ba244c01290f3197a087c62e86e920ae37f40708aff1c2101f600481370fba1f6c018807d0c723a4431a811b0a9a1e2c0c78b310e16208480781ff103a20fa410c0a70ef62fe20ffc133027a01a40ff8080831f063c539800f18be2cdc1af88351045063e8078195204901f601880090fba1f6c39c86411576206c410829d14ee20fc205913500fa063c3d98a0d12b2283c4c88a0b129a40d44f785ff02ee43cc10e821f0e3639542d8858f0d750b062328467058205e4462407d907e114c8a5800f014e01f481a4925909220ea09bc031001220ec421881b0f1a18e47488a9f201e1e3c2a6813723ea252a3bdc0a7081a3e3a385ca0d16a2283a0c7c18f143e2884237c6e91b25063e1888bbd07a24a640f583b305da3d8a0aac2f31c2101f65de9201122623740128d7c8063002439c818f0d6201f4018877b09fa11bc4be89b514c628544f58a69227e1ed43788227144e0e1417d8f1718421f242b4879d0b0616ec47d88fd110e2acc208815488df063c018877b00fa0024869870b0f6608fc49291c50c8218d431c85a102362edc539893b06be404423781610c261b7c2d587991337279c78b8a22924b434c42791c50c824ab41ee81c5124924ee5988d5d1fc51c2e49d8842806301f40188771222201f40c7800921a61c2c427883f1277102c49d470b8012063c03e80310ee21c2c4cd90d308062a24634893b081a1812544c23f151216845db87e7240a0b8c16e8639057a390a544c6350c824712492c7991249266e421840b21a624ee18891c51c5e2d82185c5a50b4212cc042423f8112021c3f34227909e2e120b5ca0f140e2d9c508407d831e1ac401880090e7205ac910870b047e1ecc3ee807d136a28544f5880f02ee089c15a837f06220a7451382fb1e2e0f4429c846d0ad21f9455b428b914e06d203ec7dd0f660a2c113829d056a0c2c20182bd0f163b2431a899b0c7e190489a819506be2cc403e42b5909e3f2a145c013206a03e400780111daa3a3c46e802506fe018467f407d92c21eac40c8d6b23fe0f742f6807c84b3102c86e416b8062063c15a80090e72090c3b89221047e1ecc3ee816b12fa26d45318a15146e203c3018227053a13e44b984e316c646846d687210dea1bcc3c5820d242a02040508aa910c2397c5d7416b801208fc3ee803124421dc40c782b50516089c03385c509f225cc4cd878b02d618e480b813d109e477a0b5c23f001200c40c7877124421f741458227056a13e44b9899b0f161c2c320893b107e213c36b84030c620af40d0825901a2485404080e52476) (ReplayFast.packedGroup 6 0x1ff48854c47888e311a90cc447089244ca105c2bb0415207e40f90650a9a4022764ca011e72274a56bc7fd23b23b24401807d0ff64864426843b107e2b5c59192a125a219d483680132552317c63a800f12ae258c017891d12360e6c30b8168a4331ff43fd8c9724323b6c90b8d8a9a87350c3c64c2d985a0d1a836cb230022457c83652d196463d2483680f8a57f4afc5284c7580b2317c63a8f8ea59f3c6c14c52cd85f627b2965c5b905f21fd295ccbfb1e3e035495c4deb89d237aa128c875175e00f40fa8250a593037c5e852bf8f32293459192211f6e4aa295cc6511acd4ab609c83cca5431a94943c44f107d3b263fe8ec8835b19540d686bca23306a43604ec98ff63b227dbc44f20d92c8e59181411f6d41b609f928d20d93ffe226915f089e004c7ff506d810e1a9426a906ca063113422780a689ab155426a4b238fba0a4c59185550f292b5e3518f490aa61f6c56b4ec9900644645288a63144e25f44da85f920be3c34538912f1e8617a42ee84eb1e163b244989030a2331e9450f9119172d4a163ee8f5c97eb342478d8bf5016d4a0e41487b31aa549ae6208330a4a3021c09f86390c7e15d46938d9d0ce60f2c0b88f3b24a2156400c8298a4a3155414a8080a2eb03848ba524b8c2a4052751c0df15523a8a901c27304de0b64120494981c2037c3d490768db72b74557407d80fa19d47398a610db61a6c6228a6e8db739cc53086db0dd2296452787ff129229b27f3c39121851b6e36d8e7380fa480c8fc8e73141e1ba47f34e738d3619d492887fb1ce6298c3d2924a9ce71ba4739926b0ffa255c517526b90ae18440108caf873232ba739c6e91ce5494634d867524a22994935882ca4a319d434d86e91ce61ff48f1882ca4971ff452a4f1d80863c724a0c3d1128148f650f89411395480e8fc87fb24061236507848d14c5480e37487fb1fce1ba43fe8a5b22322ea2900c7ad1abd47fe007801300221ff448951f99b2647de3fd91b5142930262218c08a3df27545f68a02923b003c00980111239472e48d8c25139d46d63fe8d36a023364c93690109fcf1ff45064df597a2221638b85e080fb092453091cb1fce46d450986e914b21bc43ff8a6d14ce01f453783dd13620c444bc8f6b1bea2212552c6411c86174470a829d154942a6182820515a101f6427922100fa20fa6bbcd7721513f9e1248a6123de20547f391b4a3eb184c0dd86e0a3df09248da8a6d23de28928f8c4cd00d147be1248a61142625e44d88c010dea1bcc37487ad07a20c4458b865b23db2ebc43f8aa911620304199833706ee07f28efc41117f1472e1248a1314c246d43748a590ffe293c72c8a6ca36b092436d51af9ad21ea45598dcf234303242e84ff58f5a3fd2621c74918853c0e62f8f0283c7078c104508b8c1e422a86ac19f21a93f3618a8fcca33b1f54425919190761a7c41e819f1756023a880c34901c2037c88049218bd224827fcc5f31ff13cee0a08f3a9b0b00b46c25177a22648f26d6c5eb1b593c0e02c8f0283c7256c0f151738bd23f92268c43709a103b60ca80eca27f021c9015135832e47c2899c0132369435604390d49e1717a4785421b8dea086a87fc43f171d1f2637887c8a1df0dec5ad4b238fba2c8a15ac6a1056938163898e0484231bd410850ed862247da869d1351d212aae1c590ee8be317c45554eb386fe3aca6a6c3a71a99427634d8f768aa3022c2a84fef831a3fba83bcab3175e2a2c10d8aa895a30e5c56841b39b761aec3618683036541665d78e1115521a0c8f6503f8ada1312700c4111c01409606486551ef53fa6049809508d93f9e374905e9fcb032432a85d09fa71a0c7e5c1a90d79086e3e0821b0e393e6e3e08d3d0e393c663df8a8a9e0312ac2ee867f0a811b2e53387ff1bdd197e0608d6920ae07cc365865e9d93106c3e8882e9c77114c81a4d879cb2289a124c7fb0491326626c8fe484931ff41244c379fc62802246c48d17512e9e30b8f00971b16ec3fa4ac987a20c444a0490da40e07dc3c944779042210a124c24914b6298c486803108ee2b245c68a370e7e3a4a5c6c85714b61ba43088813071e4482564ca5b0dd22b1c5d344778492298c23b928314e111de2fc8249921a00c412488570f4a2954506847715922b1c885919d1f963c62564ca2f09c61d147f38c21186e295a23bc8570c2211dc4098a5d073200824bfc8570c2a0e6c409447790ae1844409839b0732010c6818b8d056a110c7cd84770a6217040098b8a849324343d28a55049218445178745193227e4564897e8493295448682491593212c6c34249941a287c1eb8a550062204c564833b07260922564c361141a27e471d831716fa0e74564497f9fa624346818ec9107509264bf824913c52b2656489ca9933184430a8a2f1932272a005c37d001535d62068d749f730d8c1b389c29aeb0c5c7dc490d921a17e48c88d749513003c0098da7151201942ba8fe8921b42444869025192d24364868a5aa04b3b6c3d28ed517b9405e82c8a62a0234a0450a4ed997f6270273bccd3021d33fe3cb9270953f3754526403180621fec01887fd212200c43fe8a9e97cb20ec3ed8bc4972b317c0078168953f39dc5988a9f00622e543b98be514b627ac5008365042e027c67f8f8c97cb00c43b98b310f4a2bdc52b8c371c752e5654f80310e72))) (q (q (ReplayFast.packedGroup 6 0x2cc39289729a83349c35581509a4f1ff46a08bfd00f61ab48858d4102a201ec09f819f17ea3a4c2aa8e5d1a4e0f1a5fac19d033e2fd26d5d2cf079935060a88bfd00f61a741858f1d10664b4c667c7d905261e545ac8555006920ce34e8833001e3a4a662c2dd05b21cba633c2df05c61cba5fec7fb02a201ec2d385a31b222ff4553caa722152ff60a8807b0b46169c3968d150d32022c04480b3152a350412e8d9d1a4e0a6480f4b1593f2343c4e5407b8ff60544667807a95cf12bc2e746d18032005404384390fd21b4203dc07b25a90f0e7048a5c80f70f0c0a88b1500f61d9c3fd8ae7100a202c823819116252b9e9778b1280f72c5414a83c30ff60544401925d0ffa2b9c2058f1d089210e409f83cb079e1e3c15d87b303d208ac03d4b1582a22ff43b3876107861fec11985c5198a2c54177800e962b2c543ec9132962b319c58a4cc5a4ba018c3fd808709aa4ab40408f3b0322033c40286150dc92ff61e187fb02a240ac956843902a20f0c3fd925d00c640241468803010e13549568081201e3cec205819b0322098432080b9019e0f3c3c787fd0f662ff439984f7198a01ee82d807b13d6289c1b18daa97fb1ff411d8cc517fa416e4158eda97fb2ff451b5009a01240ae78e8ae6a01311249564575828215d45654f4589ca2aa2692c0651a492f862f48a509667287479589f695af3674339829902e6407a553c55315ad0f0e3fd83c3154e4b4a56bc7d715d12a9e68a81508aeb3d145f043c396660f0c2ba8439086e00422bac7fb02a215d43b0910b07861fec0a89251162515d659987fb02a23c7421c925087872ccc0a88575087210dc78e83c3231915d63fd815120121d8488583c382a21d9c3b087fb166615d409f814107862a9c56b457582a21d9c3b087fb166618fc31c85750aaa19cc5d581711e76020456b50098ff62ccc0a892e91e3b0c2c02d8ae50e5d3b2617487e89d2700cc01a873289df29342778a56966705443fd8b33199f1ff46674a9589ea2a52599cb3325a939ce1cc822f060609aa599c1510ff6476c9778e7315ce0bbc3b38b329ce71fec3b08ae69a7f28b41a98a329a3f44bc7644ccf9a2a442a628c08b0112443431a4ba7861e27e2573d1db25de0bbc0098011006a2b9a599c01315ad2c4e6a987d900212b9e85891b095af13dc8d887d92415224e5898a528fc71cbc11a81e72412414a368c7372362079c904438394460e0c8bd44ef98a228ca1e0ca5d223e1772185c73314e61cb2124c76909ee2b9c12443018b421674396424989ee00cc399415182a21ff43fd8ad70d36212c41d82491a0640ac227844d22be004c8d94151900639cc3fe87fb15ae054442b830b078219d434c869d09de18447f8913306021b4440684d120d2198437381c522b913be3fe84ef086e2d8407c86d79e623e3a277c7fd0ff63a4c7f892fd1e723b2a1e0c15115ae215c3fe87fb0782184495b84ef087210dc89985c10dba4bc472144efa0d244c48ed84f9078a04fc09c87e309dd13e6119913a87831ff40a887fb15ae442c97c83c10872465a1e0d2f925e90c2e56b8857086a0e3c5a3835709f20c2c34c869d24e90c2e1c7843515ae215c18583c1038a184c95b9069092913e616f82d9079a12640e2809887830e3c21a8ad710ae1ff4898830b19a625fc0e2861525f60462185d13101320d620a8c7fd0ff62b5c0a8910b0ffa1a743fd86992266347c1499303079a18bc319900882a31fec3fe910b0ffa1fec56b8151260608cc89891db0272416c27c8ccf078245e2119c0670cc2224a0a8cad70ff61ff40a89219249e4744721415195ae0544185913119a61b5c119835f25e60d5a36bc6110ee60e4c902881306b2493c36b8ba701310c2e3fd87fd15ae3a4c18586750d321a7476d91331666442c68fc4471eba0a4c5398b5906be0d5c1ca8d3e86171fec3fe910b15ae1fec3fe8f1d22464c0c8ed92ad06164bd465a8d531a3e29cc8b05123a606476c956830b25ea0a546a98e431a3e29cc90a4f1d95ae1fec3fe815125ea1994721828d1a3e486497b91db199e13e48dd4d1f9a3e390a368c8570c2232bc4bf8f1c8603170c36890690602400403444ef92b601a4891925f22f213bc899515d9e723b2c4e95009a012144c8ae53039756474422c8e430d3a224a2a4c5490af94c065018d0f13a94bfe00991a38022426e007909a89df1704277910d23452a5e54b84c901094ab634e92eea2c345844b792ad199d002e48d912516c2002c48e52a38c1601a2180c30125454bf642b897f0736071430a901525f71de41338498a4970e6c0e2924aa5f31984721906923a24bde7218261196a0c2a8cbcacb1d22465a97acacb249e224c185801119b60aec1e044f98aaa3a448ea8e42861745e42aa8e910cc2135c3c68973061613e2979c39501314bc68e8910a9d27298c52d873b1d26298a977c4d5027e476c946808089ab021c04484d482a304fc2248f1b1c860542976c43b107d4bae591910aa5d3022492852e792ea26b455a52e592da269455a51cd886e0a4c8e6913aa5c7155490352e194020c3c50089d325bf0d9c60b52b1a5620f2a96ec9d314b627ac0058a36a5b328745b689f6a5af01542bbc8e7098914c629985310aee171a934c3491b2e49a24a0ca0b143a25044e44f638ffa3d8a716c63f1c5a18e296ac7fb25a7) (ReplayFast.packedGroup 6 0x295c2ee84d905fe279c3b5873485ff0dec0fc82fb039a092c2e6820d235a1c1a0a1c675089a1f8435286a302861b442a28b5905be099657e8730828719d432a86510fc213f43b581431ada1e5c2ef85dd12da278c38685d301a2136478f8251017203041328141016d09966ab89110e6e12741068aa9040707b41254143889a1f8441e84b5089a20740a1860b0a3218b20b4c6d117fa15120b0c7e1089a20f442f8a770b9e12d433a8aad0d7616ac0a1c62f0c6502ce53b86750c322b7c059807d18ce05ac302910719160dec1e8831102860ccc3f28c1f0b7202e42e686c10a1a41bc0d18037139a31542ef4143a0de28c2059cadf0cea02cc32080f30ffe080a079ca77155a1aec6d087971ef902ce35187e115be19d4059885f107a39cc20582e522b61cdc27b84b10c7a046c82391672422416c40b8f6681672b7c07980b3106e1ffc35186a5216213dc25880170c7a2cdc41140f38ffe426c02386a50fc22b7c30c872f1e761cb411c801709b203cc1cf816918d102ce3ff86a30d4a2b5c3f08adf0c32353c3be822f01661cdc26c84f7028612c42a482ff04ca099c31e80692112058480a8c68a2f31e5c82f4c6989de1e5c8e84adf8d4a1a8c33a844d15be1ecc3f08a7322f229dc6348bef06bd45e63ff915711da46948bc90018f2e2d92634d16718d20c3c88881a515ee441a633c7430eb228c256fc44d107a217c3178c67200118be55d862f15bd400642f8a770cea1ffc8ab91070f2e30aa633d001089a20f442f8c67103a0f12800c44d2002217c41e5001889a20f46a780b30c6740042be8633103a4ac2800d06520014a96043808b1e3a439a951c5f30d8103fe07f8984a0ab08c482a529d889e210a916c451245949d61cf81128abf157c4c4525f887644ea92ec7dd05354946633878ea43f296c5a68a629f13274c50083811f110a6e14d8842a18f11448634e2d8b3a12c47164d23872e348a305c44d0c15486681487b51bd548566968a00a25344a450741a7834e357a905c45106bd15962b585650d753fae3b58feaa41329a43758a5aa3a713c425951d193f22df458a502b802240aa800d001254546ee3b5826aa3673edc953519b9076111442f413d827a18fa8aeca0f22ba27ea8cbca511dc628da8bdca0f01f2457461289fa96cb29545b28a2ea2f328cc5df8a56a2c328845fc8a0e8c5b1a8c3529161089a4ac40a083c7078a18cc3168298a2c30044147915f078945764d48a211d7e298a894c3dd14c5448e222808e995732ac2cb50b1a54a0c2a3a7c759145d1ca63a78a5885d71f84809829b9076110c42f4143802e12c4394863d05d6050c031829aa1371f847f542038406416e8e28a51183e28da823ca1517f2289a54aca95002540ae8598b60989b06e4626501f845e35ca804ca67149a307c5194f7d94b228bc60f8a489e771a8c3528c6488ef1f7c23b4e9388a247aa739c45120e1026604c835e9cab1a8c35280129c13003c009802e9a83102c6604d038d462cfa667c00f0022466a662c7d91fd5319627b830a962708c41c98b39195120ce4f78f391381064e3ec87948017002c0c986a50fc7113c8c946ab889e01ea0c9c00b02a2064c35186ab0ec21d9c56b88330fc6003a56bc019002213dc3f08d569067002c0c981510d561d8435188330fc711345919071108a442a355c00b03261a8c0a886d10d56003c2268bfc8da300448af87e10fc51aae3fe800b03261a8c0a886d1108a1aac3f4c44d20e11b4600581930d46054497586ab80263a4a2a2c7e1010613c439641938326002c0a887250a8a1aac3b087e90da20042553cc7122151fa60a88761032615140a8800b0e4a1fa4419c013011e2d843ea90b28fd3002c0a887df010a2a546388c648a8b05440058725002a0504565800f0c7e1f7c2a9854518e22b5a392c44d20251aae3fe86ab0022054400586d18fbe31c455346ab801608d40a842498f2e2d8211ace93046a3c748098012846b1f7c27a872c8327002c0a8919d10961a6c6818b3f0ff611348af880f0026426a03dc0871b55002e03d800b033e04fc0a887250326021c11a87691e3620144068e54846b1ff403d800b046a1fec044867504921aac27b84b1243e1e32355c07b00161a741248d9b033e04fc11a928d02a2067439686ab01022d6405b878b01723df472e46ab8aaa12cc26b8e5c849301ec0058725033e04fc11a928d0d3a067433a8249010202dc89d80b90a9a39743c686410f6620a489485d089af15ec26b4249846a155403d800b02a21c940cf8e5d09e212cc2bd913a846b01ec005819f027e021c39281511b56021c04487e900321b4479a87e284170ac414c400b82a201ec392820b0ff6002c11a876105de3454899423597ea1ab2005c1510d3208d43b487610ece0bbc023805918be002c866924a846b1a6478e830b16261a64667883284171fec0a886ab02a201ec5fa8f1d231a319c5ac8cc506161c946a08019253a08d41e683c50ffa18bc319906904160e641388ba3049135060a8807b17ea3c748c68c6716b20c2c01a86ad09e20f140a8872512fe0fcc3fe82091ce634e496e4d27944e10645004bfd98ce2d625fac5a30b4e1cb2392c7fb00f61c943fe8bf5027e067c946910a97eb05445fe87250ffa474c008472582a22ff403d8d270ec235041779133027e2fd404085550f1a)) (q (ReplayFast.packedGroup 6 0x3312151c1510fba1a9435182e505c23c742cb87950ece38ca0f8c1f101662c9459188df00fa117453b82bf0cea2f3441b8675016629dc0f8860511be2c8c03e8b25179a117415f89b514c625f450a919709fa17745f884d901a248b41518c6913d60c446e687f91fca177427484eb17e21ba437a92b920b219444d94bcd8c0a2c8c52589691342294450585dd17e2136427480d1245a0a8c634926113c21eac40b865d06fe3a12592c0b31646237c03e81f10c0a29dc33a8b2508ba0afc4a088378ca6327c2e885dd17e2388c35d86bd0b0620da4a0c9b514c628544a08a00964b02cc59188df00fa29dc15f8675149626844fb8a0b12830c5c36dc7f90dea17748ba8bf08c0b212460441f18cea02cc59188df00fa07c435186a514ee0afc42f8c2522f6177401684eb09d2181450e8d8714091816864860507c214965008525162d18165058a1524da32cc30241f191be07c43ff8a7c83e302cc59188df00fa29dc15f867521922f3419d84510db6250450e895d144217745f884eb06221364068922d180631a45928a8b10f6265c6028c1703e2373a592cbf101a240942ee84eb12ae257415f817b01b239e44e18fe713b63734559905910ee07b471f494181662f3433a8b2300fa177426c802d08a243245918bf101a248b44a08c5509d631a45928c0386c2430c6b64b2599660cec15f8b25151621ec60181b10ca2373c17c83d308d92c960d48411164931a60508e8b0106174c25a897298ab2fc4068802d06760afc96d83d106222b247018333139a3a2c7f3887b13ca16c42c88f1692832fc4068802d0676432415f8a4b252a13ac1bd83d112820ccc3f28fe71d1649040bd887a8db702cc53b88df0cea2c8c03e90c9141625645028a0f0db6177c65984e90ffe283437487a91ad21fe45d780ab0db12f3633a80b3164601f486482bf15be3c845e689f114422fc418b80df01c23f5c4cb4bcd9e4200b433a82bf01662c8c03e90c915be2cdc5e68bfd89d613a41f08bf1166229fc1e887e50666380c745887a979b19d46598bf1057e27ec1b7840d062e2cb406f80e1167700b41e88fd91b323ca45e68e10966f00b452589f709d613a41f04adf941e27bc2ee85df01be03844cb86f506321fe2488c61b00862e7a46fca7701661f7433a85dd09b232aa431c9d91b663d02059c0b310c605444268fb490c702cc46f886300fa24448b3486391be29dc0598443057e19d4431845d15be25d45268a5f0a4217445f885dd0d7a03dc275817b21c12b7e4a48743219525265f885dd2192197e068879914c61bc45578b3b14c6197c50048638166237c33a8a770ffe29f45f880d1129243242ee8e2311da2b7c5268a5f14ae27f457f8d690c66195443185d095bf02cc46f80d1129224443ff88ed14fa29dc31749499092110c35286a3209518be6c98a0f09d218ba488c84908860fdc1e282e31079237e0598fc722ce29dc46f80b30d4a1a8c33a85dd09b20c2c7e3891091bf02cc7e3845d0cea237a488c7632215237e53b88df0a42402246fc7e125261e642ee84d91c462fc415f8a371d5216e426f86c102f6386490a898a906f05ec07b898a8f73405c3dc8a4d1422396453447b98de2404239aca0f06221ffc186470d949e28947e08a6c8db729dc2ee46d1942628445068a071b661bac81740b381661ff48ec80b28cbf2bfc84b8aae8c6713a44a4462f941e27bc57f86da8c5b292450586eb0ff20c5c74989f6816702cc5338def0f324172305c4e909d60d8c78a821d1d06237c4cb903f1c1915166e78ab302d33dcc35d40b3816605a430f867502861bf492185450e861d6c4b88a5f14424b6c50783d11c020c4456487f90dee1be4789833317e203045548abd115a22540fe80e3081a3f622a2c1690166490c33a8a770bba388c864867517e20afc81285451446297c508837b07a213ac27483111592380419983e1018221ea2a2c67517e2034430f85450de22abc27584e91b26083456e920b13dd151651092db141e0f4470083111b262b2419984a70df2030455e8869112a22840718181081a45820b4c61f0cea02cc0a185450e8606940b445458cea29dc30f80b302860afc2a28a4d144640943ff8a4d12ea148453486058d763f4c90045458166187c33a8545028515260688a21155e13ac274820d15ba0d7c4f8454594ee19d45f880d10bba432422686a50d461e642a28aaf09d613a456e87ff10be412c50045458f3205a63ff8a62828729dc53e80dd219223b40a18975149a288c52b8a5f14222adc812837b07a20c4432f8332828723b43cb8d931419037615f844d2192050c4ba8a4d14ae297c81285dd17e21ea42758d6909d22ebc97380dd1e122aa20a1d0c90f2e29542ee8bf1155e13ac27480d115ba08341af89f8816702cc3f0814302d2299c5098a250f2e2964801820d047227fc17fc40d1e5505a60a187e101661a9435181692006016c7e7907084cb1bac6c941698cea29dc86487e1155a0afc0b489751446295c5088ab7204a17741bd83d1062207cc0fd8d69175e2acc7018333151603047a24169857e05a43b5822f04c905a66b6879712da283450f89e31e86380c6d48e871abe05863dc8f1682871f84226883d10be1ffc8ab844d01661a9435181430e7205a20a1c67514ee432422687e1107a217c0598161155a19440a189751446) (ReplayFast.packedGroup 6 0x252653489b512fa29445b38743129219fc6f5853095bf29a4378912095af497412f479f8166028492e910a8cbf282c524926513ed15260508b2305d61524319c74304bd18163a18a4a8a9302841758b23089a442c37e8a77057e181495f85490a4229a440c88370f561eb47b7862d8d0619fc973454984be1bc457f87b516ce30846f585488c0b0284059844d08ba42522a4ce2312c214c432f85de868717841a1871e87c31a0c7cc42eb814202cc17540dd8f3e482489040a18ffe29dc05083e100fa02cc53e8e2301ba0afc2a487dd0c0a063c5108a05143a287c3748aff0c5918be34186e90bb6037c38f8ad7151d18b64f88317132a29fc8d78a8b21e238d22a4c0b30c5a1524511462d91da01f471182bf016618b43198aff0f6a2d9c61089611bd61e5c2988a1f0bbe30e431746339442283c61c89fb062e0c32316ca1d141630e45e989f68a93110c67543e18166028406e8a77057e2c8c22683e1144228744ca895d144a288c31687430de21ed45b386fd15fe30846f585490a622fc2316ca7714fa05821f0c44d19d505864768e23234a2bfc5568161135a295c5118b01187240942ef85dd0c6627f20b0ce230f6a2d9c5578deb12c21e5c50f85310bbe30e45d391d713f20d1488040dd8ffe03720a1c36f081a0c5c63e83490ff2037c07086f70df22af445b8a8b044616c40b040dd8c3e0afc53b80a101ba01f453e80b302861f740c7862c80a719fc20683e10006014a385ca0d13de1ba46b4870b17622b6618c89ab132e2b5e25e8f00835706ac54547a19c46292c4d08a0b14922cdc37485dd180e2bfc7ce462d876218b43d08ad7012626345e0899095af19fc341845d14fe2cc4711870b151637f45de91af055a27e4708821d18f91e86711845d243a17745fe8ade8c5b26845058a4913ee2cdc374840d0e361fbc94c43b188ba29fc59889a91496283c4fd840d18fa3a0c6fe8c3d00a62cec2ee41438142037403e845d0c3e46941d88a7714fa23b457f8e23057e2c040a143b18142037403e861f08ba469456c8a7714fa1ed44b088ed15fe388c15f81430d0621cc54588f9076246bc50640dd9646037436545318d0621cc54588e7207e46e4359923f1b9d042e3cd92ca81bb1ffc2268b23014229dc15f8087011629f44768e2315ae1ecc53982e316b203743168aff0e36136458087a117b60d7c1e680ef240a043408587770a624002580c9ad149a295c34191af15151e864768e230c5a1c745b1871b15fe2b643418e2312c22a2c44587a1235e27e23d0c9610bb637ac71189ab0f2e182a316c9a914be29543d0862c95af1134351c0b3108518b652f8a4b14aa1a0c33f87a3204a2ad21e9cdeb07c10ec63da8c211bd614f43fc827b226d0c2e66590d882db13a42758e9e814329dc15f8087011602cc80987250fc23f1c22882e5096241cc0508a1f143a26544ae8a05144a27c418b816d09b2177460386830cfe037c6de416d8b2e0c2a050c08b0fc202cc80982e5010e1c94258907305c229dc31686a3014229643c78eaa814319fc341808b0fc20b94839845108163f1c15f861f02da028402989ef12aa26344fc8a8b1ad229fc0d5cf711589014e33f868306de388c7b8912711022a2c44388a3025606ac18b8b2d053e014c5d7429f87a6119414f83b080a7014c3288e4f03a22ef2562d12705f22acc1e98464835728346b48e1c82db022c3f082e520e611442058713057e021c04187371e3a073c56b84d90e7213f47f58c07005206ac4f7898d13f205b45458d691ede237e1e98ab2835700a41b780df01b63dc489380791516222c45d8879007a237c59682230356373c72748dfa24e28344ec8d6903562aca258c01709621cda351c0b314ee404c17287e115fa1cda316c0b32026114417082e508161f84392808b149e27dc505831706de0d2406886a3002e18b2351c0b30e4a404c17286a305c21f84043808b096218b6839862d1cdd12c62588da68d471f8439b430ba35a1fe20f8c2fb227902ce35286a30166004472a800f006a07c40a8830b16c201642cb90b286171d8418541f18d4a1a8c05980111caa003c9548675158a07c446f880f239e2c0463a8e5920692c0607c8011001e23740128b010acb17a43a18c1f0b9e3bbc2b285d117e217745f68e8b0d7a03842758153131618cc10d8d66960303e42f48011001e00d446e8025005e17447ee8bf112ae17747458cb30d763f4c25a8eef0aca247427585ab0a5e1ce43198d67098a086c6d848df81661a8c35281f101f22b140088e55001e237401292a918be016433a88df067631d481a85451602029a2a2c3110bd23d0c1bd83d11c021f941998bf10bba0304275887b01c6103c44a8fd90a89237e35186a51f1e1a8c35285e90022395400788dd004a19d45f885dd0ffe2d847f2863389d61d0c2f486e91ad218ca0f8c0b30d461a940088e55001e00d402c859703e24662153c7ff1b062d82151c7ff16c107c635286a31caa003c0088059006a165c48f87ff049102ce05987dd03e2054415382a31b361d9c92842a782a21f7435182391c321cbc3b392e309ed0a8e46f867501662c8c3ee81f102a20a8c695884d164a0a9c57e8d911bf10a9e0a887951dca27dc15389e0964b2bf46c88d3691bf02cc0f8867515fa0a8c0a88d2b108a1e5442687dd164636445d647958ed2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ad477e44ef91da3e6c58042798ff20c7c18e8ed304f112fe83783ab8ffe45b213cc31f063a2af400388b711f214f413c83ab097d0eb63a18969141629345718a1d0de21fe418f831d155e37ac55e8007116e23e429e827907560eb425fd0dd04410efe3f3884308a6452c8629035001e41bc48f412d897e29dc0798161014202cc7b6854909de1ecc3a18deb12c21f9c2bf85a1025a0efc3ff902512ea1d0c4768a570f5235a483b855f862a1fe2096ca7701e60584050844b01663db42a484ef0f661d0c3f3857f0b420e9c30f8aaf041a0d7c06883bf0e861bc4835879d1bd62584812879b20ee2ebc44e812c8a931ffc55644ef8e9e297a159c2b305310efe7e98641153905860b086ca825b40940968fcc82c303cc53b8161149a27f44628a5f077e135e27589ae877f297c3a18a23149a187c1df8cbd1bd6135c10f84151859135e1f08a5f135a25d4545888b11aa2af44d584d717621b6c37e8548877f29341f08a5f135a25d43e083bf1515135e52f89ad12ea23b452b87f9176235a456c43bf861e46bc3fc85490db505860798a770c3e05840a1c3bf0e8618144d48971141e28844fd8f81062e0dbc3fc86f70df2050c03982791df63dc41dd80df1b1e04aa1dfc02d058a0efc124906f13dd09263da89610de22bfc6f58aaf16ce087c56e824917e10efe01689a9141e28844fd81431f020dbc03b83be84931e5c29841618ffe29dc07980b314fa0924510816113e2135c50f424994fe388c05080b3049215fc277855f12c21e5c52a89f9174e2d9c6108deb155e105456e860a8abf1ed48d244efa24e1e5c52a89f9174e4862124c7e7253a092226bc7b5054f087c73140f3814202cc0798849187220fc59f843b088a3e3c81a8011001e004c18b82a7123d03ce36580f3097f288c3ff929e83572fa4118815521762baa079c7ff01e505561188d7281e70dec0d580f314ee02840aa810b22de12fc277879706220f446cc923d09ae278a25fc177097e13be52b897b1592279c4e784d7846242ea25fce230676103c3cb89a506220f445648d9306661bdc37c80c110d22af444588950707038c3c0415581e602cc3ef8843081645bc53b91270afe0e0c25f897514ae2adc7b881f30622380c7ec8155253112fe2bf8e23077f449c18883d11c062fe494c8d930666029417986f70df22a321c1c38314990a864438aa901be1e0211ac00f0022023c11a87b30ec61ca20d5c7ff03550a6e1e88bbd1b320a841d941aba2ae03cc05984770e26028430f8a7f03560a6c5088a2307a24a6c3b584be8537135c14d9127077d12fe25f8a2309af287c1328a04897f29fc598829b224e0efc50889fd12962adc94c8b2d008207ac1769022877f0e0c0168797141a27e494c82f302850e0e505826514910a6e13d8797142210344fe402d805a00a4603427b96fa27e20d5d28b21b6042c0bb81ab081a45ba0d5ca7705d62ab494581ab0486366436841ab94fe31cc893827b142213bc52b8a332532137c6b482f3035509ee53f8b310a723f648b6829b07a22ef41d9833304f6030409588a10f2e3f0a079c0b3014203cc19d8f6d08961f7c8c98c7481e71ffc07941cb8eb21d6c4ee40f38aea113c05081cb0aea113c0798383077e102c26b8a5912da27e45248a1f13c62e9c87789871e2e3cac74184be89af3aac1df8575089e03cc1c18d6f081629dc53f8aad07c2388c3cb9025061e4a6c51189e713360d1c1f184bf8426357a1dfd1570aea113c0798383175a29dc050840b14fe157c55684bf16c225b44fc8a57143e278c5d3857f1ee23a0c3dd8987077e0d1a25fca7f081612fc2bf87972536288c4fe8f711d060f8c18787a719ee4b9a25fc44f22be003c00990b2870702843b5809c81e715d422780a101e6072e3ef810b801e2cda079d15705d603cc86d80a10aea102c227928b14ee2ab44b08c7303962d8452b8a2f0afe43bc1f0810a839702cc53b857503961df41c18acb152a402a1c1c44f0166028426b8b3681e703cc0e5c0a1016615d4205844f20a612fc0e5861914ee1674023839f202a0e0a25fc1390cd20c0431b4383897e0e0a2cec40b0b3a18e431f8e2d0c821cc42e7820d152a27e47958a1e897f1e5c58a40f3814202cc2ba840b089e1ce43be8a770b3a18e431f86411576199c88685cf053a156454c8b3b0afe29fc0798c73152a269452b8a1f145e3dc434187bb097e2ad254ac4c116b116762278141179a135e41d84d7010a08ac39b859d103618d226bcc5109ae2a525e6c44f176f457c00990b31ffd2eb669d8e9913d12d663cb8a328aeb1ffc05988430fbe15d405091930fbe2cda394d2a7014e4aa4009891d18ca16e43b28f1722490bae175872914692cee51a84c114b12a6654c8a48966f004c81540a18166021c05081510fc2002c80982e50962022c59b92a51e6a165a59bc08b014205443f080b320260b94043800b096241cc5534b258bfe282a56bc3d721251e7e2028ccb06163da4295474f8f2e1ffc52a467f941627dc2068a1c85d71d343a7429ba2da2fe494f40a181420bac14d807d1646459a316c181053d0a6e05980a124ba0a6a2a4c67f0e861bcc37a8abd01be414460387150a610a6e05980a105d615243cf8a7715ae1bf415f808b05361ecc5db894914ee20fc42f845d0f3229346988a111b7e20dc2b687ad0c59) (q (ReplayFast.packedGroup 6 0x409417c929883d302bc05980a1001a014c53e80f3027a00c441f82c304ee13ec1d481e9141a0a7c2a6878b1872287c41f881b103a18e418883d1177a0654099923d03d60d6403483911d7507a63d98c3914ee2efc731820d217a0d7c04080d101d2186c551840319961e2c20281e90a5607ac5de8a18875302848ee42c38166028402980f9107e30e41618a0f14422b0c4cf8ac907222732161c81b15250a7e31f91350f2509de40d8e90827b02cc05080530062210c869914b08a613ec00780f91b4e1ffc954800f1c12244c1858c771239014e87387d508a6023a006c7ff015e09dc3ea87b3016603cc53b80a114fa0034675840b088a434c7c79035001e004495480f906d2317459688dd09ae37ac56e400d815e02cc13b87d514fa028453b80f3005a00c43d9877f104a187c02989f113ee27ec4f78f8f13f2135c5df8e630dd227cc38d84d9001a103c1619298801b02cc53b80af04c227dc4fc8d6902ee26340168a8b1116221c45c800d027a0e1414f413d93ae08843cf81cf027a020214fc2fb08da1ea40d78ab284c33a446ec897280a7091c1f08261062e014c4ca8a21143e135c65e8deb1cc6087c56e8d6923ca2a2a029c24704c20c5c1f0836f081a449c02983b119ba4a62130c3e11322283c5028a0d09ae37ac7318261151e0c6c8144247848e292a13bc6a30166249405080f308aa20ec40d900e80a70dbc26b8261165a0f4c10f871900a61772130c40d082a2a2c44588d50e15091e5058a1d0cfe1e8418b836f043e0d1a085c3170692037c436831d114604ac14f40f3815e0284059810b01e609848d940f381e64a9c2278e312539042e05780a10166042c12f824684c31f6c2a98a9d0c7e367409c90fc84bf0cec2258f4925de31d2123c10b015e02cc12387db10c9091e123844f02160284954844f101e10ec7e09030848f042c05991db015e4bbc05080dd14ee4b447a48843107e203c7c7801300224aa43d98025239e217c3a1845d1bd632f489986fd0365042e05780a10166091c08540f38fb603ca123c33b08963d24683910518ea2aec2a6813f0c6d042e3ff80af02161f6c3d980b30142037453b8a7d048e113c13080f8848f02cc05080dd107e097c12382619bd64aa47c7800f002600445b084d707c223743748e6317622a3a12fc0f9048f135409f928d01023f8440f826082171ffc059929d015e0284421810b01e6028436b8ffe82174a7406e80f901e7154c7f0828d0f21037687387d5089e410a057c0af01e6459a057c0dd01e629dc05080b3015e042c22088430f661f9c2d0824704be09dc96386fd0166110442187b314d20b144a48743041a1f245c789ea84ef09dc106840306bd091e06e810b015e02cc2208843047e03cc8ed8247041a1ecc13b825f0166476c05088430fce08343d992bf058a1d0c7938a971f5a3322162cb1b14d109de4768a7d0e3a097a123c4411e9e2f6a085c0af021603cc0b08247149a39645084247858a194c40c914d2251058656f8a62821729dc07980af02164afc3298f7b0f32097c44687ad1c46391406089fd061e1eac3fc8f7510fd042e4be8a5114d2298c3a1810a815f02bc0b091390ca647120b0c0af0166037407988650fbe02cc21d80a123264bfa057c0b301ba11740798a770142187c52880af170a159c3d987df101e05dc0b08a1514d225f44da8311046a1bf4123838106fe274c0d589ea848f0c443fc86f70df206cc812865104ee03042e98333066a0f6402a888311ce22cc26281fd0b721d643fa82f1048e16b47084161888204fc0b08dab046e11d2057ca7701e602bc06e431d90fe2ebc43482a101be3bea11ad2090ff102be5008a6914a225f44da845d0c3e0da4187902507c208d450a8bdf0dd61bdc37c81b30ca209dc06f80c1015e0ea462e4277955221a45d788a104ee0f64124c12b077106ce8128e150b9e2aa445281b31ee616e46b342358166028421d886503ff1f7c8c9880e81bb03cc38681ff01ba03cc3dc40dd81e6037405080b3046a217c59f883f218a114c8d1423581e60374059885f0ace2cfc5e241ff81ba03cc059844b2129058609f8ac082870cbc23240dd81e629dc30f80dd0c6605848e0915d02862b7c4d68a231d7e27f20b0ca7701e6037442f825f005a05844d68a4d0a4229a451189fd118a34c426b8fd303fe102c7b88f93046a1f0444592e7097626ac81442359bd615b481d902883ff02cc41f4161a57e042e3cc824914010376079885f016620fc08580dd02c226b45348a2313fa3afc508416182c21e6451341618dfa102c38991bf0f3228041b78317053631f2096c9a114a2282c4fb8ebf1439042e079885f01662cfc05092a1046a042a079c0a114ee03cc059812d18721ffc476884903fe29f418e807d02c215fc8d283ad107e102c61c89fd063a284418b89ad109220ec3d98deb077f0da488043ad91da41ac162824921b50c7642492ec82c33e3c07c92a90022003c009906b0492247a096c6cb01e602cc0968161067629dc050861f0e6a1d0c1df857f075a00b425f8a23132a281437887b516ce37ac3fc831f063a21a40038aa911ea239c3cb853d207e09dc8dc91f30ca22eba25fc0f302c204b439a861f067602cc0508031077e15fc1d684bf142226b453b8743005a2adc1bd83d10a8a409470181eb09de1c4425a91a70ca2) (ReplayFast.packedGroup 6 0x976006869b127609f4006909d01e61a6c681825d151109f6006869b107e09e6331900e84bb003434d8d03107e198c07992a10ffe09745db416d81e60034427884702da08d65348a630f6a1d0c378897d136a289c30f871b09d613a438e8235142a0f4c13c423594d2298c3da86f10e861c74106879d0bda1c6c274911112fa26d4006869b0c3e0e9c11a8a0108963db45ed91db0fce08fc1af859b01de0e44309810713d61b7c76e879b154908d6378871d09d213ac3fc89ab118623d413e416d82da00344238a15109e289c059831114d208d46c182a113d60e144be89b50ff21bdc37c829a854306ac8bf89d285371e743cd81ff87a237f48f640b3942a1c4c5138a0106de02cc18b840d0dfa0a6c7c6416d81e605b400688470d36112c0ff8f6c82db003442380f302da20d43ef880f027e003434d9130853f0bec109878508d505b600688470d36210c205884f144e28041b7816d061e345a0b6c00d108e1a6c421884f144e28042f6840b0e720dbc7b88a6912fa26d41878f2b1d063f643fc8235041a077437b9003063a1cdc51b84d91b5904b6006869b213a0ba441f40f3801a1a6c07981e9048e04b40b68a6714c227fc8b48a1283d3114441f416d83d204b440a800d0d3603cc12382bf02da110c42087b3053e25d44d68a1113fa297c18b85ed0e861b6c3fc87ad05861bd445a826104fe10847d1429f8f3207a6006869b01e6091c09681e902c2022c5e2818e848f1f8441d41e9801a1a6c84e87e1127504b6079800d0d36113441f40f3801a211c42780f3025a01f48a2879912ea26b45088a231902297c5cb831106f6364c2b7865d06661eb437986f51de104b6006869b025a063c17382e30f6611440798847109e3c3c5ed835f079a0f3c1b080d1023644fc8b381e9057e17b42f081a50bbe3f343cc89ad0d8a279c3a1817f1dba265a0f4c9b514d2298c51385ed13d61bc43a1871b1f9a13ac27482c50bbe352486e412d801a211c8b380f3001a211c427812d02db05847f18799135a284475f8a22825b00344238c37001a213c07985ed025a1ecc53f8e2302da06940f489ad14461d0c1878e830a7237ac65e87ad0f560c720f4cf8b034905b600688470c3e1ac442780f3025a1ecc2f682bf104a26d44be8a6914c6289c3a186f10e3613ac1628e830fe205b2096c44d001a1a6c421408d8bda1fe437986f5063a01d404640f3801a211c043808b0d361c943f0901305ca12c4839910a8167285418b8234815f0da482b90251ad2135c1f08ab481431a945dd400d801a002c05080b302a203cc87387d51076213405781e908aa04b43b3872f059a36741aa878e83d33454029412d801a02cc0a880f30faa002c87390d3014204b427b85970e5a11ec0f3878e81e700343fe80f2825b002c0a88d03109a11da079d10b015f1fec006407f956e2842006c0af01e6003403e8d15015e03cc059800d00fa439c20587d51426293c53b80a100a607a44ff8a25062e01fc3e68a6c80ff07a402990e7254e065c20587d5142618fc29b812d13fe0c5c512915b22e630f403f412d902a417a03fc3d106620ccc4d889791ad225ec4f4801b03f607cc6208641175e2a4c5548f4704562de4255401ba4d6173a006c0af2442003407980af014202cc123812d00a6006c2208a77006201fc14f86531cb240d476c838d19050a7e9549261252a205c3f28d2f139101fe50a880f062234bc4e9921b070201fc60b41b38172333200dc0b3014202bc00d812d814229dc05780f3001a04b4123829f036611143b741b394ee02bc079800d048e04b414f80b3014207a424682a10ca62ea422e89ef1982194c3a189590dfa32f46f581b2854325a44d08a0b13ee4aa4302831702ee1fe437986f5058609843e082a085871eb42838ff4853f02cc05081e922e202cc2468a5109ae1d0c50a8a01062e26d437e88430f6637ac1df87431bd6294426b8a01142a25f44da841f188614c44a04261862e32f46f582a11552087c20f80df069d07a687387d5224504b600680f314ee187c0f4901704c23e9c096426194a2289c50a8a0106de0eb20f4c0af01e6003412380b321ce07a4205829e848f003407980af014202cc12380530586110442187b3212200c48db8c971cb229dc53e880f14b6487c6298e6309b2083413090ff1a5e2442161c0b3014202bc123801b801a03cc84a90d32296114c00d4247801a03cc05088250c3e0b0c12392890586003405080f314ee29f4848802d0cbe135c8db83a924e6194c7ee88191b7e05dc72283df0ada2acc54587a513f2245c10d831721e2087c6f58ea3069d0ea653b80f3001a29f4848865f236e135c01680b3015e1dfc30f89b51402296c1f08d69054e25044398a8b11f218bc60384e919820c5c65e91e4854f1f04153424794ee405c12383a913e2287c9328a0487530ea41d6836f0a490eb62928e2309ae0f8418b840d18fa449c7b88349043e087454580df113e18b4725424793ee292439e82468753282c7e08a148587003405780a10166439c3ea919b011d0a7e1068b3114fe3e3459983470ca627c458b89ee84ef079c11d400d815e488400641e9a1ce1f548699072801b1ffc006413d94422ef4507400d815e03cc006813d0f6602cc0508053187229dc53e802d03d2102c2298961206a4aa407c80a716c2135c6b4837b1c06))) (q (q (ReplayFast.packedGroup 6 0xcca03ec17d02f60d22029c3c31c5d00c66f48a5c801b00340188151233a4b52018c07f244200c4029800d0d3601fc62b883b107e1f74953844f00f9014e018800d108e023403f869b0142014c03e40a180620034423808d1426213c5128a6d059a27fa046c03100fe2c8c8d9403180fe488403f80bf0c3e003434d8c57016600c4050812d011a042c3bf883b107e302415a87b30816434c2f69035001e004407c8f8f11ba00943a183170ff21bcc37a87ad05861eac45a8261155201cc090827f076d04b661282e48217003434d80a10062289c8b8883e814300c4059810b08ba003434d8c570c3e023461280a103b208d407c410b88ba003434d8c570d62209430f8be5021502ce018800d0d362c8c12f80b30466497a018c00d0d36198c096883f02da00c46bb80a6806311743bf800d0d364274331812d0faa3a4441f840b027a00c40b69035001e004422a8e0900c20f441bd87e5239604dc86e846503d64494176839104e505b613c800c827b18ec41140dd8b82330a05fc07f244201fc06e800d0d36063c423816d00a6213c09e8a27140a26544ae8a21014e1d0c86b87b3058637ac95a800d12ba26543bf86b1104a187c1ee888d017d04f6006869b00fe0374423816d109e187c0ec81ff027a08d6188837b07ae00343bf86b1104a187c6008fe9046902fe3d680be846b1eb401680bf8bda02fc161413d801a1a6c0c780530d6203e4188817713520f5c3fc87ad0f5630043d28ab310fe229c458813d25b612240eb81fd036a090c91c41ff8c3e003434d884702da07640c7805314c617b440790d7046a1fdc0ff4235801a211c3a1897d136a08d420782f3253107fe3d987431bd60dec07981fe846b003486b87b308a605dc35888250c3e2bfc38e87f1041a24cc5f841ff92fa26d437486f507a20cc415681fe83b3063c029833b0d6225644c88a15141e40d42f6874303b205dc86b87b30f5a0dec7b882350fee1eac57f8b6315660be447e8b8c846b1d0c2f68deb0f5a3dc42f6903502ee26444ac88250f561fe45d786f5120e2aa411a87810d2e177a11ac0a31819063e3ee818e83b32644412840b10861ecc3ee903502ee1d0c3d687ab18022ebc55988bf120e23f4219807705e60a6c5c64053a1ce1144029416d801a1a6c591825e81bb01fc06e800d109e211c059861f011b1dfc3588825021602344f889ef13f625544c685ed07ae1eb41618c01166202fe48388b5113a1fe437986f5155248dc0c08e810242098a046c08d140a26544ae8a210bda0c5c3fc87ad05861eac37986f51552037c60380bf0f020d3a046c16d062e02320b6c36f011a0f5c20687ad18fa2f5419083b3076a076405482c0811b25644c8808d141d042e5008a630bda289c4da897d142a1d0c206836f062e3dc47c68349043e087407080df132e17743f888e51bd6042c079c56d0ade46e206ec07f001a213c42380b30d36439c869840b0faa1ac406e80f313e227bc59887cc81e70034358807f109e211c059869b21ce102c86980dd0faa03cc5028a7f0bda0c5c4ae89950ff20b0c596816d041a037c8398f47143d03ce187836f001a1a6c87390d308161f541a3820d0f9a41cc69b40dd8faa28042f68a27136a25f450a836f062e35d47c68bd51ee2083407085970e5e136427b85dd0ed627ac14f88e50b0a3c5a059c00d0d362c8c06e906d1f6e203c009800f01f2029c7c788dd004a02363d6808c80ff01fc53380f30166450c681800d0d3624ea079c07f01e64a9c059827d22cd02ce03f8a67001a211c8a1407f846a003434d807f0542340c2bf80b304ba284452f8343044e27f418b89ad12ea1fe416187ad0f561bcc37a8aa901be301c05f834f8e2e43c41a74343846a003434d807f054202cc41d83430c8249f21a1c5a1001a1a6c31a42a1816608d403f80f3001a097412c8a1101420ad44fe83170542288a172c00d0d36089c05080a6859b0c5c150c40d001a1a6c56b423580fe003434d825d046a4bb4511423584ba01fc07992a104b2340c006869b02c227f405987ad14be26b44ba808d8e860dbc3d5808c82c3112c41f407f801a213c05980f30d361ac4412861f02c209744d68a111446320475f89fd1a7208d452f8c010f560b0c3d6887f1566227448388b111fa0a842bf829b0b7601fc4f3899b1a82437203fc6fd1446284430f824300fe4acc0fe42a18fce435c12cc013001e004448f4235801a213c5118d39142226b475f89fd046a41ec1c281ab13cd08d6508800d109e288c4d68c810d36187c3d687a50f563004161887f113a22d4458807f046a4acc3ef81fd04b2210a11acc811446284440a8ccf00fe05dc9598311066637cc91b4161801a213c0598161046a097452f8a2306f600343a1884f144626b44ba869b0f5a1eac04689fd1eda168466f8b968537255c14d9050811b30042f6887f011a26ac3fb84e906850a6e0c48696846b17b40b087df001a1a6c421840b1eda15fc044884f016603cc358825d12ea26b44fe8a23118a3dc469c9067046a2ee451942359f262acc453823484bb1e640594235a24e05b407080db05f206d4235416d8bc23a9c1a64161801a02cc079869b0fc64bfa059c0f302da0974059800d0d360a6c0b0822704690a6e079816d04ba02cc006869b25da08d2059c00d0d36340c41d883f101e2f148b8844f0165) (ReplayFast.packedGroup 6 0x31d4487837b00c20f443f285d1123602e41c88f4b021d054e0088013001e1494853800d1af611dc953854500ba029c21988dd06de17442e78153121e20e418b8b2d0312028c3fc84f9094603e43448a8e82a711dc953843300ba029c1b785d10a8a0e9c25d846708ca054c0bf8219054a07ba10cc525214e00346bd8477254e10cc2e7805d014e0dbc2a280130022003c46e80250ace08645d7887f113a221c7b28cdd094226aa2b3c525214e00343448d7a89770e9c25d84330a4a429c0068d7b08ee4a9c02e80a706de17440ac85450026004400788dd004a15643448218897701741f180a68433173c25d85610c523d9405281851142227c4348a8b135608641a345598ba205642e788dd004a2ebc0308f2b1c2a1fe40ee84a31551151629290a70022004c007805d014e15144878c75082a105c29290a70026004400780610ab2159607c84f90ff1156629290a718ea004c008800f00c201740538477254e0dec0068d7b0866237401287f90de61bd457a8a8b157a152606f8df48a8b01742058c5f00b20d7c3bd453d90c203e2011c56f00462eba298c68b1ae21774252853e8a570dec163452598be004c0088059001e14944a98b030022003c009803500b21b1c39b8b0501f1149602e852501f23ecc053452580ba023c05384190d8d13862058419238d017629284e1255201745ee90a68a4b01748538011001e004c49c452199f6385c4c586bc80bb0044009800f00ba03e427c850780c21fe202ecc5f00b201747c7800d1af61384954845d08ee4a9c0098011001e237401286430cee1592270c477254e10cc0098011001e2374017802518be016424690a7001a01746bd8f8f00c20da43fc84f901f21bcc37a84e1080a07ac48e85071236036c69680bb0bc23bec34689968a0f184c5c144e1891a429c0098011001e01843fc84e10dd2244a27cc0110026003c01a80590b2e1ccc12c87650dd6244a277cc911045138624690a718be016402e8f8f0022003c0098061001a35ec3fc8477254e0da421980130022003c46e802f004a01643798405123a1dc413783971236135606d8df4880b2bd43a18ba509c641443468404896301642cb92fe891b1234258891d08660044009800f006a317c02c8733011e42b43b287b31f1e244c54d890f2256253c1fb84c10b9e190425fc855104512c60088013001e00d402c8d13091b03e425882590f7a004c008800f188a20ac33a868b0816242c92c8f8f15361232258c477254e1d0c0098011001e1bc45ec8f3d08161fe492c833f1f1d123627c890e88f71a2c622445580b2165c22a44778ff6203c3d291fe88b711041ae44558f2e0962219c5e70022004c007802f0bde246c5ca8011001e004c22a85eb123a17bc48d843306c20e6c1ca839d014e3e3c89282fb08b61db43b3891301f207e479f445b88aa0044009800f005e00d42f385eb08b62472238c68b16d911562f692a6886710cc07c84550e864a9a22ac455123a179c0088013001e00d4017873908b71ff45cf4455886603e439f91fe8867003c02c8011002600d45bf441f89c62d3a202c0df15ba1c8438f87c11bc50f7e0b9867087af194c53843d58582173a1e9c7a514890efe42b8611195d0ee64ce800d13710ede00180a520fa189c2c5853e87631a0433b83ad940600344fa43a987aa237a1a7ca710cf629121a1c5570f190c867158d4d23f50b9659691bd06990b3612285d3058328dc2608a5a857727d420c8a1a8543192c513429b9a9a2cb214bc21709c21efc390427f845a318a13ec9f7137e27c472689ee84f33d1c131c7a71599098651e86431491097e61a8a450c862942129c769162507fe0ce822e83ef21cc47785df0bba21ec00184ec80af42a48f8403380820e5c0ec80570bce184c01940578a6648942789098806707dc020839703b2015c0728059037200cc1828ad10576126a019c05704122b442388041072e0764072805908720a5c0cd81b9021e02e422281f719aa08c40ff803309e2376c29741ff81722cc40cb819f0816033400b81ff10021e3c1298d651576403a129c82d14ba360c5354205a25a44ba0ffc72b061614bc5c588230c6e07fa072c27104de0c14104405780ae111478e4057a15204b4020825d072e076410290530872020402b80e5197601a2102d0a9025a010412e839703b2081429784b5099a01a4019826f00ae1ffc21c880f1fba4aa2019c05901ca00ca102c12d072e01043958ae504e209bc21c830500ad04b65a28be9087e2b9202bc1eb03ee3354020825d072e0764598845b0372066c08780b90102032c03487ff080e126c1298d731d9240dc2a68057066a0da409689f683ef01041cb81d908fa11fc5c9827115a20164912819b087211140cf81970bce185c309810f03ee216410287ff0411097627884c90a5d081605c81eb00ce018c10280cd002e40f4297872b0f1e1564598863f066a015c8eb83691b0627f2072c3970196039202bc0570ba108d652282338f4a28f2117c6a9001a1ab2004c00d001107fe64b812d825a17420ecc22f060609c20b6c4f30b7a14ba09ec643017f19dc05f412d986a190c52241218116021c181827100b61242072c0e503723332085cca904622ce205dc381062a02ea05fc5ed191243ac35d84b5193102ce3fe87fb229d028649385d2811b1174940407f9ede)) (q (ReplayFast.packedGroup 6 0x9bc49182d90612019c3c985570615039631780e48f933ee44df837913e10ec61d889f68f7703a458847b9a2da49c2123c83f167e091c227800e8f43112c0b0883d0b4e08fc3f3904b05c63c3c1e683fb016a051213cc0c104f11e7e3cc8a408f17106423247858f8a48fa3bdca2713a628045288cd714291dbe4c989c28edb1f6c3ee800e8ebb273451f8dc114951d3e1708e191232064a3a0c66b16111cfe642800e8e6b25ec4f647319436104c50440b7816e020213ec27d14051ca641e819f10751c2e3458a3c8daf26444ac80788d8b20fc222800e8d6b03447e840e78d8a27841c089bd1ada35ac1b086b50dae003403889d901ce27ac1fb895f02821ca46838abb0e151ca600689ed06a6279a385ccb50a262f8a073c6c513c20d846b58d6d070226f436b800d13da1ad403889d90d0231144f288111a5e41fc1ab800f01ce08dc3298c1f0f4a277454b89e28daf27844ef86770be61ad436b89eb0e3201c44ec83f70e151c664248c391a5e1c36351883c8e17257c3688fef01ce0d6236bc6470d7a20645d481a3079e1b444ec46c59ada0d846b583810d8a21544f5884f13da00844ec86b5137a071436883f320d20fd4697907f06ae039c36b8145213e390c9278357001e29cc7ae46d7879a079c16f823d0a7a36aa368c49111321b2e84083568d8b26f40e286b50932125415c908106ae1ad6220843513da00844ec46a9970a0ad4354469f888230e415a883d0d3e0b7400746ad838a184c37341a78d7a069c35d46a98d3e003a352c943001d143e28791028d371a7c34d445f8eba117a351c5a7045d047e3d5811e8d371a84007467f8b46197e0ce800e8c770e4485c46339b26285a317c0191b29047608e8e5c8c5b30a419a805f06720c541f28f2c8c2f1d0443f8e411e59057630380c70f52174c063838100be1c1405d833902ba3cb2308c6e90dde088a305cab90f1d16b61c58b468b3b0bec3a8824a8b1f022404584568b17190c5234581881632a22bac797147911661e583c5032e11622b3cfd30d7604a42c088f68acb258c4e14561861e4b7a2acc295079515160b58a128a7b428c3c682ef0a8e003a292c74d1479141e0ce901489f31f5c3ec800e89c3408417080858872003a041c0690cde0c14914408181020214041800e897715c43c644b1838a184c69144558c96291a219c64b14850d363458a44860f21545848494854b177c2ee80e300ea13b2151ca5b0ea227aa14bc84f1f6909661588306843300648cf41379452003450d402b88a2114c82a800e805300a40158bd112a903e63b48020814f17cc35e408f801e1a7c60e40618d16255a02ccd21140500d63f7846c805f114c00740138b72384a008cb59145d003e0178b610022004c0078f83004b018407c8013004a429c0078011006a12c2017c025214e00440078013006a018422a80f8804b003c02c80110026317c03080f9004a023c1524025904a0094030918d01f10096017880f0022003c00987ad00b20d344158c5f014e0a5c09b84291052062c20588dd004a3484349890b151644ec46e855d111a2aca047c7b3011d00be0179125002600440078219054609641a6882b1052102c33a8d071fc234846bd431b866a0cc40ac82af1dbd0a8e1a6882b08160a8c00780130022317c02c86eb06361fe21a6c0110026003c03080f9006a1ecc8d842a589c220aa030c0130022003c62f8059054a254c5818061160a429a152c477254e00bc89282a5014e0e143a58061214e085c20c834d1eb61fdc5b685db0e3d0c6e18791c6854b018485382970022004c0078477254e00bc892874b00c2429c46e8433105620b43e882a506e6085c8e4834d0fee0c6c18c8ca50312265a219c061214e31140088013001e11dc953802f224a018485388dd004a209c02e82a5802600440078c5f00b204de09b8952852f00bc89280130022003c10cc225121d05fe5ab87cf0b1e1c820a9c7f706260c54434898f11161f4438e4137886a0d7a030c0130022003c03089130dd2141a030c0130022003c7c1800d1af6192c03080110026003c0068d7b086611dc953802f224a1d2c284824502b2192c15788dd0b9e15b45d788f1113a21fc47186fd004a0e9c63a8f65094226ac2628af7052e14fa030c013001e0044909405d842e0dcc3a5871d0fee0d2c1a381870de61c8476e8c4301b6037c4cb8aa91206260a017c477254e10cc02e80a7026e0dbc29290a7001a35ec017864d0c92151412180130022003c46e802500c23cac62e8fd910fe22c40a983350ba607440fe80df124d054e29290a7001a35ec017864d0026004400788dd0c92151402e80a708ee4a9c09b836f00c23f6455988a718ba192c4a786432552211c32080c704ae38a423341378a4a429c23b92a70a8a0174053824300260044007802518ea243c1bd806107a21fe409b83331fb213e4060853c805f1494853800d1af611dc953854500ba029c21980130022003c46e8025005e054c63a890f06f601841e885d101921fe400d85cf026e3f6431184a303ae15848f641538a4a429c0098011001e018429290a70aca1494853805d014e11dc953836f005e00346bd85450866004c008800f11ba009429c85cf0ff2188c25186f50dd23f642b0855923d900be29290a708ee4a9c2a2805d014e10cc0098011001e00bc62f815312a6) (ReplayFast.packedGroup 6 0x324620905711063cb4463821d04364062163c94d142e0b1c8fb8a131322256464e86dd0ffe2854432888d0dae31ba36ed1f7142617b45068867058e208419d91f7142626444ac91b7102a218c59889d906d2396c7848d831422331441c81bd0f52255438185d31e3e02e436e89c08e071c0c7aa49559ef6173c70a8f2e90cf253450b82c710421174505895510ce28324aac68123ee284c3ff881f1429219e50b8a0b23ee284c340901b0be633d44c889591fca2fc479c8867114e39d4545494d858e208427e893f14160034504833b125625345088b311b0524fe4278297127d24ae8fb8a13132228343ff8a150bda192c72d85d123720324251850907da1eac96b4821867628144108a0d0ffe2cc450a8b970c962824006892a90431e944108a14929b47dc509800d0faa282439684d921d520868fb8a1306762cc472d86eb142224ac006894d10422824396884709b243ac505492ba3ee284c502836f0676285c1908d1915090b1e1638a150ffe28340e3892b05e9071e1f48a170ffe28348fb8a13132225640e38a0492570b1c50a87ff23ee284c2f689ef12aa34bc1c68839087a20420e3c37b038d0fa604689ef12760eaa163c92b140a0b1c50b800d11522822163ca05011a47dc509837b0dae219436c82c718021ac44c8895908363f241f4885110310b1e4c88959058d24ae8fb8a13011a27bc4a989d91256285c43286b109fa26444ac87ab0eb622343d68055175e23fc2dd8d8d110e1a545f88969830e20b2495c84f125525564f7895313b246dc4e091f7142626444ac87ff0522283406389551809257606385d112ab3c7c2b581cc92a708c471b838b1671253e3439118811f023c44c417982f228524a5c5f1140d25263fb871706950eae1d58a108db717b44c889ef16621b6a4a1c1c5071a126249fc69b167e0ad481a492b9ce61a6c59f8e3b107d01fe064807e90cf25647298b4082f3190c2e8881902b2173c2b68991055e2ebc44e8627014a04a40bc86bc876f189c31183b7025201d429f46dd872e43a236bc65b0ada46e20f4c7d103d105ae4c886d7132e22ec1108c86814347dc0508a0514260dec50b899112b205ac50a87ff141a071e3d485ed10ca3c241c386d915161e9c0e346d9883a326a1c3c7c503d3106c41541c7956614e48f9831510cd05ae50b899112b21eb43d58865231d02868fb8a1313de0284045808708a207a47ef904a814347dc5098a05001a282404689ef1322256434d883f1076102c0478453206a15fc59f859b02d6028432086e30dba068c30981c7138205241c3864908d624ac17c40a1942249f41d58a14811b028404691b514250ef64268ac7088220f475e86a285531a1c53a86bc854b1a1c816412d8eca04b471b408d814227bc5058fdb138217fc329808d140a0aa41528a1685530e34006844114121ad41ac42a592b2306a128c4bd098223a44c8895904a209e67848f2c84a30abc15483310db20942050ca151416028450582a513b21fec50989ef05220dec50282790e32285a13cc7fb14260dec50283610ffe283413c80d11ba909e6856835b1cda283a050ca150ffe28343fd8a130bfe028418a80c1077902864c88a150ffe28343fd8a130bfe3f946b4827903f62ebc4ac8f470142185e19487f884f328543ff8a0d0ff6284c3a6899112b209e43838263097a23a430b8aa891d30c5406083348c2f28543ff8f09141909e63ff8a0d132225643fb827906690a963ff8a0d0ff6284c2ff899112b20dfc3d3893f142e3f944a081cd0d02375406082a50f0e2c7c5a088f324f10a963d3837f03f21d3481787070f52098c25e8617111e23a4152494182ba301249fc797142227bc4c8800d141224ec5058b250c863f946e08e151fa219dc053817b01c6223c131493b908e24e60478c2512671a6c41f4863942a090c3ff8db30ff6284c1bf830f066a03045d6893302b228343d3899112b20c6c3d4826310c63d1c1078f2d0e0d24ce3ff8db31279208669588210612315a492c8bb0445140626285d489ff13fc28085ce9247211441e436b8b72294214fc36b053d247e8359076815f17b405744058bee10123d0c00d0f411e2e3fb8dec86c70d8c3c5491d8dd22d2214dc33b0535246e1878c3c922f180c7744913801a02ca39dc60916bd135e2f484d68c031f5404e407b827601ea0d6c60103590a9e39d82a682831f543c64135801a35e2040c135010104ee09d80808197032c04040cd8282020200bc0170199051600b8144802b00540a240ef802a03ba488c64b13bd243e1508a1a9217270c4de8d991381241e3218fca9207022c043822f031d23de42786a9984a1aa247ac68d01c22fc246fcd2714e113ee00c84fa88ef2134604883b107e1f6c222847691bb02e40688114811f3094229808e918b212c44c844f089a023a44cc84b107e20f43ee869a87af0f5c529487b94e23c34415463f998a20e208ece430239150e2c1872082cf18fc0b3814100d2150c04048658bda2c82428c65b07ce463c4438851114a008c0da4861838a184c36f4839801e1f5c04e48378bfe174205ac4351f0e257c1fb84d10926125412c82b1168e267c05a808105323fbc85a8512905f10a467b882e8e33110438c481f8be623cc41b480f87da33f23f1c0d11f791f3636680b9127d0c2e2cf8b808613067c78e42d984e6)))) (q (q (ReplayFast.packedGroup 6 0x34f411148d3a01e357213cc85d14de294c46987ff0bfe173c5298a6f133629743d485ff1c2a26e44c082789337032441b499386263cb42e748d38c821ffc2c5882320ca264c85241f183f21d6c1bf87a9110621fc469887903e20fc24c9c54d0cce44524c7c81124fe0d624bdc9df044a28224bacba9142d25ce414882b0d160aea4b8c64b148114a62e184cd0a690ae64bf839b038a126424a90f5057201a40b9816f0dce1b34294804692bb215c0384959878a1124223800e81b3036406a8a8c872700ac1c98ca89013022c043822f0e49114e4ac8ea1013a20242298eb51085248e63883091245256e3cf8a44909b21344acc83d1cca20ea4a6c5a318e125063db8a408f6b29543da8a56927f298c3da8a6892573c34531490b93ee294c4498a9a846b1ff411a48c5897a1c1a44cc76b17211b2e220838d038a250c24a82b90d95219e4278fb51265218e33b8681026d19163b58b4484fb1f0c76040f78c1a19dc7e880f7014d09ae323916a8053200c1d08a7f074e00a40068bbd064209f4038829b03d64a6410682ed249246ec004826a80530f4453f83a716622ef419980291fd2218c4fa89bf13ee030c3068d291c0606c4207846d1796357c36086c30cf2191417c4863977a07ac53f83a716620f441998803074210347e28bc118fe4a6407b820d05da242c13592490ed61dc48a0846f1395091e4238246811f1ff4047484b8f823c6223bc64b13e9023e3fd910b011e46743d285f884f720f441d844d0d35047e8608729179e003a047c08f1132200c69c905e811f023c21d844308821114598869b001e11dc08f87df0619047e04784430d3611dc553408f823e212c04791d8823f047c401905e823f287c431827b023e467469c411f90c647dc3d6800d147a2e9c4b689a514aa1fe437986f5023e2fe2431c8c51a71216e06389c6908341c449947e98ffa34e2123c2470fd21a6a410c02123ed1f463b48b448eef107467946dd8c821b7a327c64f19f11b6e7d586e28d530c3c7af4617902e119228fc1c91739144e1e787e486330c6461f42c78d2a3fca128cd811855073e21e843f001d051634d8840828305040ca8014828349bc0ca814481d7213c5cd40dd96720d5a046d1f7142626444ac80dd140e180c163808d0ffe28343a984c10b9e174c060856f01d602343ff87a9141903ae5d78f470143185c383408d942a0b1c8fb8a1301ba281c301899112b2028404689ef16620da470a881907da2ee42e787f910fe2ebc25b8869113a1be40ee86f514220d1c1a58a0f030e04a40758a17001a0504504853720f903ae4328c6e811b02848fb8a1301ba281c301808d173a2702046d1f7142603745038603142a02845cb8a05071a34bc40c83ed1c2a0cec04682c7132225642e885cf17720c9c25b887f175e1fe4434889d11e21bd437c8a0f142224fc50b88650a7e3d945048d1501d6204481a40a18a3e0cec8fb864124da28543258a0904a2031c4e080c1001a285c32d82c7142603745038603132225643d6887f112e1aa443481cf0f32284492785131d5a0282354c4db1df238e407140a1867647dc35490351a5e216c05046a997563f9c1af91eb24a5147e8fb8a150c9628240068a170cb60b1c509899112b227bc598836910ca3e7c7af8a8b101e2aca246ca75036d094650a864b141247dc4008a1301ba281c301881704a20c542e98337066612d40f5837f0e2227641f4c7650011094650a88170cb60b1c06e8a071322256412884b70f5a21fc43483130ff2075c19b4251a3ee284c06e8251140d0b1e1638a0d0ffe223450a42c7a3ee037450384c10192284c128c6030ba5073632685ce838f256c3c7417986d20c3c7cf4101883214aa075c43d087e40d206ec0dd01d6283c3b589d90ec6283439c91f7142626444ac85ed1b660dfc3cb87a7128207344008a11138202e440a886313de02340e3838d1a5e184c0e28dff022600dc28f90a316f503ae06e810113b21dc40bc8a1701d646da0bcc0dd23ee1c4c004847b141105ae348841d10590406080833b011a1ac406e91f704861c4c0048a0909fa1ddc3ff8821142a281432591c511ee1b6a080c0dd23ee1c4c0048a0909fa27bc43187a5125503ae3ff83e91e62283206ec2c7141e47dc509899112b21b7450a87ff141a1ba439e85ed01ba03ac4ae81f90e0e130c0e680c904a103ae8fb8a13058e283c3548a170dba28543ff8a0d01ba040437485ed0ff20c541898e5b038e27bc730817909fa2764075816b091a40cc30989c082031f4480290f281d747dc5098959034607144e080c71346040425e80ea891b0e2c42a8aab091a40d475a843f0dca170c183448d8b8216a437240dd8dba28548fb8a13058e283c3ff8a0d02f21ba472d81c710aa27bc2f687f90d52285c148837f0646184c69781c513b2174c55584b501ba123236ec17909fa0b1c50786b10d521b6e50b91f7142626444ac87430f7a398462286950f5a22343d58e668d5305e427e800d14121b6c506892b0ffe27bc50a864b172e281442786a923891b6e1638a0f0dfa1ba472d83e9236d05e61638a0f23ee284c50585f30db6285c0068a090cee1b740bc46dba3ee284c505808d06761a0447986da90431ffc4548a148dbb023419d8a0b23ee284c4c889590ffe2cc45068b2506d21ba439e86430b9e174470a8af70986) (q (ReplayFast.packedGroup 6 0x263404a80970f06103420c89911372211c3fa883b8f6609ea39ec743132a03fc4c68095012e1e0c205841913721fd43d9895110850ee604a8093012e1cf44c887430fea1ecc3de89b9077210ec41e88431092213c33a89b51342191c35f4761930a181c7d7473d95820254037806d00d60134024809700961d843ff92e50e7a1fd43d987bd137220ec53f89518cea43223b0c8490ec226e23c1c701224d1d8604a80970f7a1d0c3fa4081810201a20b7c39712a103fe3808095012605bc4ca85ed08d6102c3b0865f13120244049835706be0e4407f476180d601b4025806f0092013432f8989046236dc106816f132a1c042f68ab7136a1d443a18abb155e26023a8c9a10e9317cc3a4416f8bda05bc4d087498ec21e0a0b7c5ed0e0202440498ac70bda1d4432f8989024226640b789a917d2136454488c282df1d2462c4121838a0e2c30987710962010468690a901d214a4034816f02e2048400785c11ac6218207fc0d101fd1d462f6804b009a01ac036806f00924b943a88ac313712b1e7d789848ea31d444d0865f1312213c13f869b25da30e44c88ac1825626d23a8c5ff0126025c56080d11fa21d441dc4ac18bfe197c4c4838b00de01b4035804d0092012c5888db70e7a2aec58589b88ec319dc34083b88e031d84560870113692b0e5448aba95832b044d08369131a2a242ff8ac315760ee2380c701158226840498097158e4a8a55dcabb12c12b1e33a8c390d0226e2561c6471c892b063808ac107022612560c5ed0cbe26241bd8995038a2a244b087b3157626e442784411556051255dc7b30cbe262404880970f7a26a41188737168a13643b5850b13312a2632f89890e9a1d0c5444981937224ec4d6476186f626523a8c6810d81197e32f806b00da012c0378049009a1d846db8aa513621d2c73f465f937201ac036804b00de012402687611b6e2a944d8874b012a025c3a889b5130204ac3cc820d042e26444d6898d08961fd41af87b30f1e1e347b682930b3e197a552ce5715492ae60638ec4956f0f9c7f44aa78ffe26d2552c7fb13692a8e1e28293027e345400747618ea226d4037806d00d60134024804b0ec21e9497247618ec21ff44d8875b1302083439787b312c1260604a809106fe3622463cd0b02811d4671287510ff626c23a8c7510dfa41123b0c06f00da01ac026804900961ce43b092e5118e41144d848c78ff61e944da4761918e1d844d88739012a02441bf824f041a2a844b049658e6e428c1ad48c78ec626643b0873909b226c430188c38122025c2854433905620a40c5869308662a2c690899c886734844b242fd9fee0bf2212cce714890fa60958a16859717fc52942c38d3a10e49774249860a01a20efc3cf2155074e08781130c26011a095c3e91226074c21982c3116a22744468a6f1d360f74188822504920cdc060812b0ff2077c1da41d39d36074a124c3dd103215bc1f48311128a1fe20e9c2490f4a0f7440c856f0f5a1e641f48311111a0b0c441889d116a22cc165812b06660dfc0fe800103a64932095c88d062203043fc812b0306230a124c3dd086620642b787ad07d20c4463d833706c20dfc0ad80e710e2220c43f88a3118e03043fc88c30816077c4c0878919523dd453241df884a109c0ef824891873a348a388c303bd10ce1f483dd102a0c440068a97103215bc2198aa315e20ccc59382ad10e2220c45188c7121e1e6416580a5154a14240954aa580e610447288e8c85970f7418883b521da0b2c7284aa387ba206440a837b121d10ce1ee89131032003421947db909e30243ed4a97935e2a5c55187db909e29fc15a87db00492a8e1ee8a9d8f32003454e4a9787ba1e640068a97153b25c440c4a97935e213c6044a95909e0d841bf838101ce2a5434d8443060612640e289cf184a48aa54ac369109e00345c2850913e92a4e0b9859b0dc52a3e3258a3c951b25e45464a7f907a20ec221869a935f00341ee881504be20624a2c2ad214229fa489ce1b0166244c40a808f04be2ea2489ce1b12250c265fa8308918701cc09543e997520fa472b89b08e030da44c643e9935e262418883dd0c96200c4ce87f91186030419b81eb0e0226941f487110bda376a461c3110ff201b40358049128a2284461812b03be43b24a2c3110ff226244a2804b07ba22c453f8c7b177a0da44ca898d151e21a437a8f0915112a3e37686f31513269409689a894ff1c0474b49af8c9608941dc49ab898a368c276499b8bfe38542e78fe51e5925d61298150920f0bbc00748d3819e005c75683588cf302cc4f6837f14dd16c6193883687af16c433c86ba82cf29c43d28a71230209e45378a5d02ce29c43d68a5314de0f5c469888d08ba2482469c5ff1739059e33a8a530bfe0f5c53887ad0f321eac4dc888d175e227447889751752234c48391cd001e154c6ac91d518d6059a483ca71148e091433c8f650b9e128429f48d38cea10e49778d648b17312c388427984f228a45298fc114e1139e33e890685371bbc7f6427984f229bc529918324aa02f450b8a2907a229bc3f289d5066603046eb8a29142e29bc7018dfd177a17fc12183d11372260437e874d0f5207cc49390a50b9e19043288dcf0b162ebc45b8aa91e8e234c2738a6513360e4414d44e79f36212c38d84e71c21266e1218a290e2632a414dca030536) (ReplayFast.packedGroup 6 0x21ce0168f4690e300b40248de490df0124820486d809200b48264869805a306a431c02d009235c2429c049134d21360168049124d211601688528f1700b43c5470f80921c3a41cc049132d201e0248f048b6700b402485b28fa301246e74787805a1e1a3cac02d009238423c1c049005a38823b4c02d00923a223b0c02d13151d7601680491c9d1d460168d5e8e9f00b44374007805a001a3a4c02d10d91cf60168abc8e1700b44344701805a2aa2339c02d00922a2a32fc02d0092222a31fc049005a221a2fac02d009221ca2c7c02d0092220203cc02d009201e2290c04910e1145e024888280ab012402a44e1809221fa263c0491565115e0248bae880700b40248b688767218c50e4399a4120b043834341a3ce284a19ecd9f14250bfe3b5863e85b3421439b42d78426087c4f2425985ae0962139c8ef09d9098601688f30a41053e1d983bb029e0602128c643106d04767de833d163900b601687fd023a25b20e3c32b103100b60168978823b1e943fd897c81ff01245f880df10ca20b447983411b7903c62c7845705d21d3a072c44f078a0a341e3813100d2033c684883f01ca206c2278cb502761e3441f8847108a1ecc0c6819521ce003404487ff14f6334c078857d0966172426c8ba30a32145c088875d0e361ba451e8a4904c202fa078ca7b0aba127400684b5098e29dc12885d30b9e47cc07890bf149503c6024802d123a1ba438382ad03a23bc2072c44f078e0f140678cb5027604c4684883f108e21141468069001a290c52780e5098e004c51a40e5949e12cc26c8a771111033e14a828d027604c42a58068803f0d7c1ac8391003d024603687950ed21fec129809101ca0efc41c81c7100e03fc3d9872d0e5e13c4115820504e6033c078834300ce0472078c00b241a02dc07884030c7215343394273812203943b487951072071c403806d04a603fc3d9872d09e21cbc115820500c60472102c1b91dd6348a07fc3bf01660b641df80ff0165071e04880e5077e01b412980b30ed2071c102872c838f1da404883991026039466a83bf00da094c059851d038e08163d982fe838f02443b483990ffa071c1398305023b1da4397822b01ca13c404883bf0ff601b43ca88390112094c3c784e106aa002c09d825f078e0f3c40c8d1e81cb1da4048820512fe01b412987fb016603948fb812b1e210396072809107321da43fe820512fe215c40985e704a61fec005811d08e30b0478f89d2823b04741efc64b17f63b2a08ecd350bbd03963fe806d0ff602cc072800b0e161e941a640e58cea02441cc87690ffa08144bf804510ae01b43fd80b30f2a039408e87d706021e3208ec00f037a04743d98e270e5904761ef90f502390f7e2e286e307be047662d849481cb039411584710fae003c0de811d060a126c827827288e31cb468d8e26840b1fec3fe806d0166081403680b304a61da417f87b307731cb426c839d9b36177217fc0ff05b3002c8fb82c3953606c61d8882881ff35944144095922647da048c25300da1da4048872f041a025204bc3b10bb9025605987fb0ffa025400591f71226289c17f8a00812b024c5228a2708e22802048c0b30f660242049cce10f4a2a3a048c97300162a12036c0930ed21f541ce8091109a023c00687fd00da025451b8a51148a0dac70940959b3600343ea872d09b217743d28d8080db071c03640938ed21f5404887d10e5e0834049809519ca280204ac0930ed21f543e8872f041a003404a8ce513e90256049808f0ed21f5442687d1012a0ec44f889f70c8e06c42fa86bc812b024c3b487d50e5e08346724093811e1da43ea872d09b200344e489c70cee444c2ee40918e5a2534491406f84be2e5a036c04105b101ae0248ed7007d009e0248027156901363218c6c8093012455289b0809719ac411404980960134035806d00de012404892e515121ecc3cb87a5135a26d41dc89a9012626e43c189950e0203fc4c68097041a26e4391899107ee1ecc3c68537012a0b0c41383c702362a8c315899c85871c0407f898d012e08348874095812e083407f898d0e020b0a049c097041a03fc4c68701012a024c32f840b08d62cb44ca843b1321197e41e88470ea10ee6025804d00d601b4037804901224b9454487b3012e03fc389865e8123025c07f806f00da01ac0268049009602446db8743077226b44b087b30cbf058c3c743b980d601b4025806f009201340488db70e86025c1068aae812302444cc85f7012226643ac865f131225843d98765198e230a048c7010122024c3b080ff131a197c4c4830f012e0834380874913420d2c06884b1132a2adc55342c38816443a04bc2c3133217dc048806f00da01ac0268049012e012c1dc92e50ea6371428584d915422a221dcc2c3133217dc048809707721d6428543b98cbe262426c84e3215e26a2161c75100de01b4035804d0092012c39e87b315122694161898125cd0b0e39e87b3151226944c2865f13120ee44d4876b0faa26e439984d901fe263438082c312a22652544c74d12c10b0e3ff89b51b3e1a2c095899d058626424c2c73d0cbe26241dc89a90ed626144d687d9107126163cb89a513031e64553473d8cbe26241dc89a90ed61cba1dcc3b90e791e0e07f87831319254620c91268f0710643c1473d932a1c0439e8951156e26d24a8c74301fe))) (q (q (ReplayFast.packedGroup 6 0x2c4104345975220648fb83cf0016231a04ac7fd068a02521a6caa502a10d16005834507be08d21a2c06d0476023c0058235016625fc3b3847b1b1508ee00582350c9633820c1c1a3022501b60368183001a08d47348aa90ffa08ea1a1c5e90bba38544a382c084771e9452a85f10bd2194c44685cf0f5a1eac31184a113621312036c7fd00da2aa411d8e69102a3fc44b18eca80db060c1a18767047601b43f443438686060c3fe8aa9068a20146958d38868b0e7426c8f330e590d0e1a1818315520d1441a880507710d163fe818312de0d0c6cd8aa90476060c7348653008e0d14406880b244a40540d186bc868b1ff41848c571a710d0e3fe823b03061d9c0368d38858317a42ee8d851c2508ee3fe8183077a08ea157c83f1d6a1c3211dcdf91f8239a20c1c23b067639a40598653122647dc00582350cf63f04416882911e6188c31381830b1a25b211dc7fd04750296052814d025108ee734823b046a02cc33d882911e6194c40c82af0f861e943d589f919ea33ec972423b801647dc11d81508573227c339423b956a4762036c06d1575027606885ac80c30184005839323162a9c0a84061872629c40308235069a027411d8773077e2f8423d8a63084a0a8e26c8cbf105108ee04e839314e208d43fe8a5b13d60a8c11d89d30bde0ae4531892b0bf228041c787e306b50ae603083930476274c2f78a71069a177426c8767197e0e4c538834d105108ee0308393013a29c41a6823507360ae416083430ece2084690882d0f664b5465f840b1aa63d74279898f04750d0e3fe82a30726296c531892b1cc50b0615c809d07261ff4538834d14b60b045a58a62858301843b3897f17c22bf439942b9813a0e6c1c9823514e2083415c8857231629445f0906314022d041a28fbc85730834030809d073627ac3fe8a5b1cd6298c37482171402418c8fc409d872629c41a68a27072608d4538806116da36e4690882d140228543d9892b25aa102c9418767197e3a842788343013a349409dc13b078d094e2618df081f305ac04fc8f30ce501863fe8a5b00c24a5c3fe8a5b146e27ac3ab82c10bd61e9c38384b90f521bbc048c9250ba501860488393013e08d451b8a7104a60184531409f812228dc3fe8a5b12ea27ac94b875707320e4c048897513d6002c8fb8a711a3a027c07c880b02a2027c42b8091071e1ff44ba804700164b740e28d2f0572045c8518d1b039d03e63fe809112ea25fc96e409f872602444ba800b00e247da048c0f9001647dc04884710c2a027c1c9807081f30244238861507260d3c51b409f813e274c04885e70ffa0b045e1409f812228dc1c98615225e2a9c4ab8a6281231ff452d8ab701f227ac048809e81f30e4c5388a010ffa296c07c800b046a0d9451388df05f62db477083630d221a3c1f183e50ce61e9c263436581f2002c500847106ca0e4c51b834f07361ff452d8243008e1f3451b40f984862adc238839314e247dc6e48a27073647dc4ae80f910252ade50087fd14b63cc453144718ffa11c247fc87304c517e6531892b1829114e2dd805511fd0f563808262869f294412f834f18250e4e2fc8ab707aa1ff4229839300da28049048e5a88a71ff41ea8ab713761f542298abb8faa1cbc13bc78f05be09da55bc3d50ece17e2310c62109290f5651b808f14a217f4006825f0ffa0f5255ac09100e12ace3d584c6956318fc3d684568d731ae4236498982ca0502492c0c1019226223a7c74f12492aa673486810cee02cc0068234954f1ff4552c09123b1249e5778926954704ac5054aa182560232428c18d032a045a15bc26f056e09c2295c6d9180217b45908b970a56106c42848c7871e2d1c21a88c721552a3e42b81c5181d2a363e18672951718fc131480390f2197a11ac803046925be0368d38840f25bc10348039006370a544c7991489022e0458087045d29ee32f88b9044126e658484be936b2be432f49b180aa239a4d6c5171d7118be3d9815488a308ac317402f88a200ba4ccd2d5133126a63d98155150d2246045838b039e22424d0c9a1001d269e0fa83ed127926962fd89cc934311246d5499d94ce0da44fe439f851a0f2212dc1130222096c1cf499b94de29748798a6493331edc533435b98660d6a4cbca4f24ce19dc0068a42932b35ac4f4836513fd264e222923518450dce3fb837300ba1e2c67b865e932328fc5d28a2a931b126412c83cc93171eac4c4c70108ad261631f845693030bb407fd069092500b601680fe809301245464945809225124bec02d0092266a4bcc0491afd25ce024802d132507c602481f0820300b4024810081b300b402480d892ab01240168954909700b4024884a90a30124016885092db00b40248b6a875301241d4415d805a01240ae42638092098a0d3c02d034d2586024802d1bf518b6024802d0c590176016804900b91016024802d0809054e024802d02a51f4e024802d0fa514ae024802d0a5514c6024802d0a6107de016804903ed254601680491e59008e02480228637012418d431d805a012418e494d805a2b123f8c02d00921fc214fc049005a0a7a00dc049005a006a057c02d009202ba493c0492201247e016804923d9230e02491ae9117012448f488980922ac217cc02d00920be2443c049005a3102441c049257922060168049231d21fe01680491f91) (ReplayFast.packedGroup 6 0x2914205812b14121eb4415882d086a1f144fa830f1f3e31742ec8cef022105360a683f5148e102c0c08b05147e21540258e7b148212fc6488ffd0f1a28244bd85570e6e26dc11889f4830321542058b0908e619ac1f5414d87ea291c20582351486105c0e789f5061e02145048425079e0ccc6538f9f0b6a2ca462e814d05720602212c85500962c142e28425147d021621b808488731e5c6e84425861e0d1c106872f0a321cda20bc5951cf61e3452043f5909e29fa158ca3d05da08d452185250fea1e944a08a4510461e3c1588c9087d72cac3714297909e0a5c15a8a7f0fbe003a0ddc2350376290a1efc52111550efe2e186ac877319d434d8a47105220b420587bd1c6e28fa195c3b906c208d4521837b14360dfc4ef836913ea0e044e385ed02562f243d687ab065628242638435195228fc3a188170f322a543d28a47147a31143de84330242418480343bd825628221dcc81504be08d4521832b90320cac7bd43a18d36217a1cec847127609ec3d0883f0fc21a6a1cdc12b148a1ffc11a8a4306222ef47dd8a3c873308d42f68a42872b1fd41568569098d0e4e3a488aa85030a041a6c005138d0a0607a865d0cb60e4c15685d3069a0ca40608895059a1fe44b084a7050217721c9c65d0cb617341998313062a0ab41a68457112a1c0424f8eef050317840c480e2842308d4521888d0b9e1b5c2e884e1064e1fe470f81d58dea1c2a04dca3f061e075440782351486291c1878f5f02f2223404d821d042219cc1a68e150eb9084614082351486291c108830f1ebe22343e78b350f5622243fa4281846a1d0c521409b846a290c523830f1ebe05e4446809b0e8605fa108c30f1ebe05e4446812b0e96269c10b8c6102fe19cc460834d05023854108875c83ab08d45218a47061e3d7c0bc8a1b147e22340ea89df0e96269c10b817f069318fc3d5845683ab08d4521830f0bfe181c4e38a3b038a180c51585e7147e223412183970962343406880b917a21eac3d287ad066a08740ea433d80ba1efc1b94309801a0ba63ed879e84b73b440068dca84ab29940068a3e83d728f40068a5c832303841a4815183162fc2088cb2101371b5c4c2408f811e187c3ff8a711406275406d80b314de48ac980815114060c3c4ea80b314de122406d860723de1e040c5858f0fe2236472c8430811f1ffc0598a6f13aa181c0638a7108aa1742014c3970196043a005c763061200a404d844f088a064441a82e908160444005808f074207ac10690af211e147428d86e483d71f241728b3113fe26fc4f8917f13dd002e3ff877b00160e52088c7630052026c2278b31088a06440cd8835061200343fe804122b6044453b8255021e07ac3ff825f0b15095622780b90ffe264c19941118ec647d43098529022205c43ff867083d707ac12a90af09b20cf412d89970bb9096e2ee8bbd076500a680f9067088a06440cd87630e5a13c42798d7304560c2400680290ffa1ffc1c984cd0a1e144412d80b9019619c436f825f14ee17421c9cd730ec61cb480f9067033611143ff87fd22b6065c278839301721c440f5844f13260ce21c9c22b016d00a622784450e5a1364184800d0726248c7bb833d005227c450e83b30ac900a61e88028867b0cf45058677141100a65989151005241e21c9c445089e00342058393011e446c1cacb31246a04ac8a84061801601821c9c7c90ede097c5cb877a871f08043b28eae86eb0aa470b896c84c30aa4130436580f2236a1b1c647183d0d6e3868b84869f277c00689ec843f087c20a8346869b196c2634345882e01f42334325846a290c133865d0cb6205440b87ad064a0d1426390f7116e0c043a1893d06623c4c1898f9b04421c721a2c3250f4a28f43cc8971046a290c13389df0ca61d9449e8477046a290c5a287d50a56291a192c65d0cb61eb427088b10f4a08d45218267128a3c1c0fe43018fde212c232817d08d90b3632e865b128a1fe20eacfc309c1001611a8a430c0e031c1c085d1000a205c19c4005846a290c30380c70ba2197432d87ad09c222c42e984b5102a097c0f581d5000a12dc25e849f1c3e128c0fe8a2b147a0c3c133875b0f3211dc50d897111ee1c44523876310d643da0eac0c70c0e174432e865b07021eb427088e31162131c4538457059a0ccc77b81d50e010b3630380c70702174432e865b1fb6174c1f383250ff21c0c0eb84c503fa2e24145cee72115099e1c282fb0c2e0e1417d828b0eb61eac32982670f5a3c5c22b84c7102e229c47e846d02fa06d41808607191a0b3431f430191fa21142c282cd859e07242dd428b87d649da133c3850f560bec133817d102e11b2133c2d31562164c2c88d9e8477131c14541c9871237da0ddc9c714120dd493d40a78cee029a0a8c30f1df5025603c88cc8127031c4e7406d86022462023c1bb01d2045a005c093001602540e4804700da18543fe808f102a3d8c11d924b10ae07141cd922510a22632049c093001602540e4804700da1ff404780b3072a208411d9063086a2a3c366823707ea234a049c00b03921ff404a806d02a21de44bf809283931ff41a682350c96002c0368ba9103233848fb83cf10ae25fc5479229068a10e4133924a80171ff404a800b069a08d432587a50a3e272a005c7a50ffa272c06380950392205400582cd0469002e036808f0166)) (q (ReplayFast.packedGroup 6 0xba68f980c90e0a18b2170c2cd148a208c1668a450816012c17042dd859a2914205804b05ba0b86648883f0816009452387311a0e026a16ec3cf059a208c52242cd804a286c1f38819004a0c9450d42bba586174a15cc5cd1852220a158c5cf0e0e07ec44142818bda3dec61485d30ad612f422b870b062a14e212dc7bd1ed6138c5b187210dea29ea0f1c60f170d04c611a8a430bda3004088404b83c6012c523869b0262096c4238a45025628247ae895a84b7291c08f8c2512b5080e26c8d9e83c7012c523869b046a290c0f1867504b628ac2fb8ba5147e080c51e87a5148a211c8384203804a286c33a81310096291c34d89f504b628ac11a8a430bee0dbc3ac8ecf057e367c5f8899109b2137c07080df203e197c39b89df0e16083417d820284b7012c4fa825b148a08d4521802514360dbc523813110de282433a85ed1e72367c5f889c709b20344309827b0d9e1b4c14089df04ce174405c92748503184c3d28041147a1dc4299425b8096291c0f181311f61012e02585a9147d012e0128a1b0096096c52282351486009450d81310cea367c26c8281057620b2140c7370ffe08341188a3d13be07e42ce425b904a009450d86751b722f9c1c386d910523dac5048a410b1e18fc45581310f1e0a3412d8d510d5d096e1958815004a286c3588d09079e102440c8149006a008c0da421192b207b64c483cc83c704c433a80251436078c1708211148e07b44fa90390f1e2502108c1e3089a00940dd8a1a83db009450d84471b7228220f1c40b0cea1a6c4168a468263379c0988a4683770e6c504414d804a04d650d804b846a0dec5214025826a291c0258de7004904d6012804b0263209434d87dd14821e6412d8574813710e45204025804a291c025809b147a04d43cb8a4111ee396c4fa409b804a291c3ff83091489009602587b3026229143d687ab029a33e4263882b00961ecc0988a450f4a28f43cc8a41077a06ec1a687ad0f56053404d906903c628fc3eb81d313ea10a43ec802502ee19cc349882883c708d4521804b0f6611743a18b05105220640c583ef098e115c46581e313ea10a4422863f0fea05fc10b82fc83c708d4521818b0e86071402587b306760e34368885302420b3c8308720813705340988a45069a0714025832b0f3229043d983bd03761eac3d6882508ba019444688191056131c1e781ed03c6026c4fa838d21561b4466981412105078e3d987d703a6078a0f6c819009606ec3d985e71c2a08442198a3f15061f5c4fa81d3871a263a0a6c131148a0d340e282351486012c3cc8a410f660ef40dd87ab0f5a209432e84c7105620a40c581ed03a641a424882ed05ba05342d5859b0fea1fac3ad843313be2a0c65489f483a701940e941ed80961ecc0988a4510561eb43d5865d098e0d341c681e393ea10a421941d38f561eb432e8457102e012c3cc8a410f660ef40dd882b1052062c0f1832b0666030405c8331038a012c3fc82cd03da1c04121849d0de6074c51f814121464a3477541e380961eb43cc8a41104a0c3c4fa814d0b3615c44c791488303271c11a8181148506ee2058085160a1f5c51f4131846a290c42a8131038a271c0dd8823079e0fdc8e18a08837708d45218131038a271c320818190b6181c2e8413190aa012c098897b07ee1ffc4118a3d19221e5c5208d0723aa1684042413190aa012c3d9813119220ff41828c5b092d04c642a82351486012c3d9882313721b8c1fb85ab0b8628ac3ac81810fea20ac1768ea4819f0f1465a80cf0f19020e040878c8097020c85b804b1b95020e0258a4510aa020c53f8a47026228244bd831103020924033866b0f1e208c13a8355079e2e3c6a289f483030e2c1cb81bb13e904c60258a4510aa0fdc7fe84ee80970ba4523888d0f5a1e7c0258083025628246a9878d0f1e04c40a68819079e033e1e3808185260a34067800f0a8e1544040414d8f56115c44784c7046a290c1958641102e053454188f30cea17b40028281138e0cc4474886106261c040718ef91455053633987c3086504c6149828d046a290c0bb8179001e27d42a3855101022dda025c04b148a1e7c0258a45029a04ac5048181065611743cc8a410f1a1e3c2ca8571051a40748348069001e04c404d90ab13e9060604182ef0f1a1e3c2ca8571051a003c8348ad500d105360258a45109e2a5c13d8a088097215453f804b13ea0c3c11a8a430106291c0f189c7029a144c42a86d5092d05362d5804b029a21541828c91104616ac025814d06062c24240818083c716ac025814d13ea215404181c5072e092424a857107ee28243c68ddf1481053611a8855010625ec1fb87ff05620e8a025c8550b56020c0a6811f148e25ec1fb87ff009628f41588797092e29040e18d0700d105360a6885501060e2c12485c3008a078c0a28181148d078e1c5824900ce0c0c11687ff03c609a2124c85516120c1c24981c30491060611a8a4310aa16ac04185bf0b8615c40078a2b037a1d643c684991282374a0a6c855010608d4521838d038a250c24a83070d3e0fdc2df85c30ae2291c5048a2b00420c0c007878d0c7629041188b67147d020e11a8a43029a0cac1b4837f070229144fa89df138e215421e81cf010606042df89b8810721543368c910cd60ff40414181838a0ee4371414d846a290c1fa8a47029a) (ReplayFast.packedGroup 6 0xe8e03088008107020c3c743a180c20d7c11e85ad10bd0e6e12f8c1e8733061c201438380c220f41d0884286b7018469583a121cd0d367ae800e865719ec3218c12864b188424c42af88820aba030c7fb00c10ace006800483cb079415942e189521c2a140c643143908ee06f8786846b169c2cd86de82e705cc204423383ce07b466441598352107423340b3a3ee284a04dc0b314dd024666d87930f1e11642d0895880df0dec7b0404b83f22ffc198815904c50016002806f148900de2af8838800b374401b8825000a359404d8a1b0096106420d8235148628ec3bb837b17e22194784863f0cbe0a0444b80c1018e038a025c00514762d0401bca47009628fc11982351486026c50d8005147600dc4fa830f06f61ea478485ff0ff235a44be86ed0e060242119ca3d00de372a025c06f148a10e40378a470136286c11a8a43000a28ec1cd8a0906f61d0c025823308161134227844b16b6119423390271af627d417987ef035215fc65e87948467012c11a8a430136286c1bd874314822914119823b0f661db40bb82e10fee0c4c18a8f9b10721c6a170c09b143608d4521839b14122914832855d06f60cc409ac2ad0a7204d211dca451482012c119823b1086012c11a8a43000a28ec04d8a1b06f60cc415683330736282452290650aba19d42f68aef1d163b3427089ad03e61c2a11dc09b143608d4521839b14120dec3a187f706260c541878f9b13ea3db433a809b1436001451d8235148617b42ee892d035220e2119c09b14360e6c1198a088097026c50d8a41148a0e6c50483cf009608ce65a83c7078a039404082038eda1e32025c09b14360f941f1823514860dec522839b1412102c22589f5061e3efc10f804b0ade04d65a889ac809711342278d7b0afe112c4fa80051476026c50d804b098e19cc0c481a9178e1fcc35f409f862a1c2a037c815000a026c0378a1a8137026c522879f047628fc09a809b148a04ac5048181000a359404d8005073228ec523809f04be0aa204fc005013629141cc8a4711e61eb451d8cfb013e1d4426386570d75060621d90e6813f001451d8a47163e027a09ac09b148a1e7c11d8a3f030208cc04d8a45046a290c09a8a470256282401b819f0332021c33a928d0faa080c8714233800a20943534181947a026c1e94135800a026c522823b147e1a9c04586a3045e00dc0958a09087608cc2d1809b148a08ec51f90e303021e7a04dc00505c21a9c424823b147e04d4205809a826b08d45218005047628fc17086a7006e27d41b4830f068e083409a844522b208ba09ac005047628fc17081350d4d0c2e8128920860f102c71b42e1847628fc1cc830705b2291c1708be714820c2c1fb843512be0f1465a808118310c2e11d8a3f000a28ec4bd8829168208c43d9840b0e6e30c400e4307860e27d2184c75112f21b02183c23b147e0b645238005147608d45218cf505c21ffc0168a3c85c308ec51f80050cea0b646b2414f926e053a16cc8491f8e2cfc36242cd839e38da11dc005059a08ec52282d905ba291c6b2882c85bb0fdc424843b25da20f43518199157d0b6611a8a43000a28ec26b87430bfe08ec52282cd074e11740a884030ffe28f473188c3059e19ca057c2a7015d0b365048311059a2d4451e42cd8476372a15cc79b08ad0ac6167896c84bb195c3b086c2847708d452180051476205412f823b0bfe1eac3d687f90ba21bd43798924847716c440c41bb88522cf20c0ccb5251a06640a6c165002904c60cc86aa806f0014098825f046a290c0a68a09089606ec002803702622914045867514761e6460f8a4114561f540c08d2f03a6419c18541bb8262286c002806f148905360028131135e2912098c1311436110409ac849013734ac04d4131806e0014045813502620d7c0ce867f05b104c611889df041a08d452181310eb60bec12581f91ba104d622581ba826300dc00283610262277c11881350882212422d819d06b504c6002823514860e141c48a1b0e32271a01bc037141204c461c839b143504c65228037141204c422090e70f3d04c60028a451436097c58b4037800a08d4392844b02c23db43ef800f006e2f6c1af81951686120c40e885e806f3db411889df0e4a1f7c007844b21ce08dc6d5819506b20d8403d8727041a29043d98797147a00dc50d8c39151100de11a8a430eb6001451d8f1717e6117c2d5803704ba28aa027c60306f6013c1f2853901920ce418983150ba6174426084b702ae1c0423688ad05f607f2012c7a90982313c2b78882800b00145228dd10262009450d823514860dec0a685ed1ee2001435887a911063c244aa4131800a2914025c7ff0f4e28f2002c14d046a290c2f6802514361ac41958f711f26012c4fa8fbf0dae00145aa83df04ad012e025814d0656009450d8f93148e1b641c3813080971e7c0a6832b004a286c11a8a430bda3e4c7b8804b0d6204ac5048f6d0eda05dc36b800504762d520a8c18702a1053601282b1148a286c5cb82b1148a009450d814d06490ac63ff802514360ac44238a47083a106c20c8815046a290c0a685ed0d6228f43d487a705d2131c44188950ce62fec70a838285630534205804b056220fc52342b185c20b741668a45046a290c0128a1b0bda1ac439887ff20ca28f4292855d0f523d3417482b105723dec70a89730035))))) (q (q (q (ReplayFast.packedGroup 6 0x1043a1845f000e1ba438a86f5143e1dc477a8533096a16ac2e785d3247e15bc49240078ff202fc51082e31ada00341c089c309b2117c274861306c2010402384fd062a0c441898323000e28142e885d311ce12d42b584c50a5a1e943cb85c30b8210cc5119065001e0a4c4ac42c18cee0b022a6c681103d0f0621a83c08107354c041439d88960e722a3c61f0d5d151630f86708a57187c33741478c3e051a002c63d0009149631c8004819b0334002451f8a9e001228ec6690009146e3188004826704cc00241398272001209fc13f0009146633380048a2b1a7400245138d320012288c6650009143e331800489ef198400244f38aa60012261c555000912fe2a68004821b1fdc08642c18c860b021dbc64b076d006e00d833289530da435443c1871a1b42019c76b00650e6e1cd83c0894f465404d449f874e488a24bc38d0e7d0b16162819489133e240ca448396ca05321c4c475248d07263af81c883c70e240f1443d909e1b2a02bc77100ad00ae21e8eb0801700ac00541d3839e074a240c76b12a500ae3b5802a843315cc10c44778ee242a214ad2c50329020614a808088eb26940b244738bda079a08fc847023d11c63a6809a88cb1814119445f8bda08a222dcb250165116696d816485230a4405944558bda0652227cf37031911368eb814c888f1e2404d4445a30a05921abd25501350b6e54081e681cf039c11a422d89923bd2004c2e31ada0e044e1822d008202fc1b0908724aa0d5c20582db04e2002458e800481e302fc96d87431842288a074c67517dd02fe1c089c31ada0b8c1b082b714320d841718d6d0702270c3dd836105c635b40068381138602fc92a80e91c0e160441540e986c20e044e184fd017e08c40748a051952311c58889651e06325456984f515d23ab2074c3a701e232a205fc23103562f6c50f8a0506221fe4375812b144624ec513400d9ada0b8c1b0837b070228744e180bf144208c415b8a190c120ecc0748a29001a00140d58bdb21d6287c50284d90622165c6c18a2281d308c41a98a231622034407490a316f2178a15bc041056d0c2e60f873b0cb2195c3d688f314ea1da205fc37b017e0c2c50c44398c6a001221bc63700090c2e50e83b31dc502fe389837b070235b41d980bf00121dc40028a1f0f522874140830a817f0dec6b6838113860ecc0208a1d188a28a40068005050202fa15bc76b0462226415b8f91195110ce0ca837b144d10963a1871c882f3114531406180c22672204c06113290fae0308bac87bf01844cd43d380c2265a1e6c061255d09e6030827882cf01840b3434180c20d02024c06100910ef60308d54877301842a243af80c22cea175c06105d500260308008874b01843d743a180c248ba1cdc06114f10b8e030915a851f0184884428980c248ea133c061230d097e0308ba0847f0184779423980c2186211ac06113d108ce0308a4e84530184512422780c22172108c0610c3507b60308a6683cf01844ff41e580c221620cac06114d906360308a34830b018430e417380c227420b2c06114c105860308774829b018452c414180c21df2098c06114f902b63118629030a02b2036c06d0e59043637686ef063903be57a892681171a6c113407b80c2200400ac08b1e1e112c03d835f19920b7c14c81e5002a03bc5eb85ad021903be0458b430236112c03d835f1e1e0b7c00a800d000a03bc00787df1eda19d434d8c350c4d03be225807b06be08c40458f0f19920b7c14c8067001a018c3388b43002a022409d8131031a156c7b681610e5612cc25a84c90b8a03bc42786df0bce041c0a085ce81df018461a890081170f3c54e801480f7112c006807b03da0f1203dc061001a112c03d80ef05c63f5416f808b078e11d41e78bdb1eda19d40688015029a0e4491d85de829b0184006916702822062045c00d089601ec07782e31eda022c03d800d0236112c07782e31faa3db433a8015000a213c89f81070c4e05064888267121d03be6d5829900c6050203dc44b001a01ec14780ee80f743ec03d40ef81de1a6c1138015021b00343cc89712351041e0308e4681df005400c80d1001a00147e891388033018453b401580c2112c006800514da006400a8f6d01de01ec14781e70d360d7c52891ab0d6903be030844b01de0d7c1068a6d14d2041c863823913d6298c3a58aae820f018400a8f6d0d36294400c844b01de19d47ea8a6d001a0e84833839b146d03be03080d1002a3db433a8bf114d9005600c844b002a03bc0838b2f1b55041e006814100c605946498f0e81df01843d98a6d08960d7c1068a730fbe0b1453140158032112c006807b03ce00541af407b878a05341e6401580c20034225823317b6006414482e3001e169c0b080ef071a0434083885f046a05cc567801516850066225800d0112021c03d819d032a08440748f6d178a26841e381e5003208cc5ed8475047e33a410390e50eca09b427b85150e21081e03083a480f7112c1af807b1eda43540cc83ae80f70184225835f041a29b453487b3040e01ec1148ca313d6298c3a58b18840f112c1af8019047e1cac3938be913d6081c030800d000a29b43ad844b06b20d841af820d096a13241dc8a3705f6313c513886704bd081e10387108773018424e8a6d096a132451b85ed122e47cc2e980c112c2092a00fc0e9003d) (q (ReplayFast.packedGroup 6 0x10241b081c5010e04ac4f781a3092a4594248884f0606111c3cc882911e601843d987c312da05dc007818f0473156c115c4f30363144c21c41a394020b8c1e790691fc6142415984bf1832111a043c18b03ce48ac17181c51402102c22e836102561eb44f78087140610bc159884f11ae193c24a84c70aba41a2043ca010f5a04ac0c5840904860b8c22e80871fee0bf421688bf1191021e4138825140204ac4f7818b0cea079c91582e3038a102c00b844f0eb211741b087f51fc616bc4b682bf059e021c24883cf20d2206432085090229021e2d58a01025627bc0f3922b05c6071400b844f0eb2033c0438d1113f5033e1e784870db5021e043800f0fae033a043c0590a9d00ee0f3922b05c600ec04384091fe2025e42a9229060a13ba01dc1e7012e111c0438017089e11341c0840904860b8c1b089f70076102c0d1403b83ce005c22789f70b72182404b8447089a1d4c1c0840904862d4c416868709821434415803b0f8a200a0d1c5b90c121d4c22e8095183e1cec0d1815702fa124417687f50f521e9c3e28308812b1a1c34288270fea48fc7fb809505f9025e00b844f089a0acc04b804d13ed025e17181b1140221240f38087089a48ac1b081c5052e125421d80968363113440a90de822f19ec3238260822b12fc21c4087879e1134171811507ee2cc44f78017089e0b6c707829b065a021a08ad0df0899025e5988b5113f5021e00b844f03ce1d4c25c8337019203041ea4029822e141c370401783ce48ac00b83b105c600a40dc89f7010e111c204835300c2311408a402983ce48ac00b8087088e00a44fd87bd036100a60f3922b002e17b401484d9012d00a604381e72456005c20485ed13ee111c3b5804106c200a46ea852f01a212d445e8ccc840b1ffc500420189e61e320c1c12b13dd021e0f3922b010e068c00b89f70566079c32180a6810f079c00b89f70566021c05c825082331e942264087802e27dc0f3840906c22c1c6664017810e079c20482e306c2060c00b85c30492184c02081c502322e0c1028ff10ee208b413782010161081620480410c260b8c0f38b8301a21364603408788120b8c1b081e7002e170430981c5010e08ac10284fb048108ae204804105c6184c0f3801706c207140c185c30492046405c8ff11dea11cc6ed40878082021a00bd22b0306102402082e30c2607141b08239002e021e0439014802f01043098b83038a141c3098041038a046400b886102e22a44102c613038a010411584f1040a405211cc6130082071408c8239060a09c47f887710a5214cc137853500d2080425680ca84e3215464886e6847309c424c877110aa3fc20c1c61306c2102402082e3038a2e0c0cd9014802f184c02088610a6614b40b88771002e2e2a08ac2ff13f5043e09c800480b70da40fb40579e161a042f987590b723aa439d8f6b0bbe05ec4bc87850ec100a6204922b0d6216ac66580290112171c2e485790082015c0cc858a80af48ac2f9810f21f2016a014c6b1199616ac915836100ae00a42cc81150472113c2e585791c260acc21b844719a61a040c1873a822b00a42cc85ab0d62332c02b8409245617cc020810f86c2384c15984470d0224a43608641034639dc21b40298b561ac46658057081248ac00683610b8e1724007822f00ce15e4020830300522e64293811519a6016e709843680531ac40068409001e0c0c91585c90082171c2bc822f19960d843b8802904e20b9c02d82df0f2201843ff88430872111c33b8799082d00a635884092456010400683610be60e3c02b8029021d015e2f986b101a20da41d885de80530104264802900ad043e020838f0ee207643588ccb08ee474c01480690b7a043a2c5ce130009043e3588ccb001e171c0dc8579021e02e466985d10c8600122c0c7470e8608d21bfc37f01cd15d61c089d5139a485c4e44569940201ec50a42b98e020ae22b2c50f0871157e06685248ab713dc2888068803b08c400e4557827e145429245558a9e003a268c6f709a10d9e1b381728aa706542a8c12b016513a640a905c89a31be4492449389d2041c82e43c5915208a2014c1bf00510dc610b837085731e7415c420b886a0f1483184d109263324105454f827e0f1a285c92f182d06be3d98830828f06640a341a9835e06a44c244e983da1e5c0a64443908e21021ddcd9f03290d6e662835a86bb1f5442391908593160c27688ef1136038c740862685231424159418f8c9630ba0c4c0df0e7904de204884f08860c0c1b08f51245503c61c082910256274a06ec79900c102fe2ff86811ef62c8416388f30fa219ca054c23701b9011e2b487f480131a544b48ca0800f02fc51080071432138c1b082e306d235b411f8381017e28840038a1900120afc3a180f1201a414433a8189031e096c51440098e8617dc8069051008e003c004869315ea04da004c1891386002443a803b0a161fb45b187210dea083453d90bb059e20ac514404781a206242bf800910ea00ec28587ed16e21c82004c0d1111e18fc07187c1062a02a4390820d05920b3c1ae83bb105628142258a28800f0e044e18d6d05c602fc0068361000e00243098041008e003c27484b508be301c46e85d289d3170429685350b4a1dc450f84e91452047c8fe44e994422d3c50f4007817e28846b6800d0702270c26c84e90c26) (ReplayFast.packedGroup 6 0x1024030804105c60d84019867501961904329864b04660e3c0e28613096203b429240cb85ce005c1478033002e0184173817508120b8c1b080cb010e0f4a065c19506c205945d480b307a611ec1c7406595de1402019c06102ea00cc204836105c60b9c00b81950f4a05340438c4502c900ce1738233002e065400c8653038e174200bc1750812018402082e7002e0b8c1b080b700ca2c2406580331046212422383f307a6006408e80dd028e0ef4058806922ca0a34305808481bb02dc119813b023100ce03282e3081205d403082e706c20374019844681bb02dc06e82b280670b8c03282e7081205d403080b706c20374171840900ca14740348305104a032c584817500c202dc02082e706c20f4c116925b00660ef409b81138c16065a019c0410ed607641008af3001e00cc62640dd846614ac0df81711a1a33342f386b481970b9c27440658ffe05d417380610812044c17180b707a61dac0328849088e019c119804106c22e64247822d0196019c09d84bf01b9051e171884905ce10241b0847f091e04dc7c383bc826f058c95d406585ce0b8c204817500c202dc1198041002e0d8403286410af6044c3b581d902da006400785d1037202e4666819b03fe125416c83f7088e04665ba80b282270b9c0b28815002e0c3c5a8905e80cb0b8c41183f700ce0194204817500c201041b081130ae604641f9890d0f2640dc0b1896704de09a429184851a190466173840902ea01041b0876b01ba124a089c1130afa0b9c171840902ea018405b84930a6e08cc25f864307a6188a089c2e3081205d403080b7199616f408981b9001e481c1f9411380c20b8c2048175016e332c173806706c2044c249882307ee019c0328041121a1e4c81b816312ce24d4137411385c610240ba8061016e332c41183f700820d843b583f301bb24343c9835504dd02de42a80970e821ab42e18b0880c30b9c0ba840905c6037408c832d00c208cc04b8b0907ee02dc24987ff0432134a05bc44705ce0b8c2048175012e0fdc059813702261a2c0e288550e822c2400b842306c20fcc3ff83af016e1b8c0d784ba816f179c0e28855012e1d0458483f707fe1b240a3857d0b3e152c2a3819f033a126412e88bd016d09764b3923108a1044e0ba82e3038a215420480970e822c241fb83fd07fe0d8437082710ae216fc1f99207206e003c4b3819d022504de171840902ea025c1fb83fd16121d0417384930267080425f9037000a10e40cc813680c3046422382e7065a037440a818d065604cc03082e308120b9c0c6832b0a3a14640348305161205d41b08201032e02cc12e8287001e06e440d849a84bb005c3c787b31535065e14691d5010a146c1e4413385ce1ac41968119088e03740ba801708120b8c1b081970276080409985c910461ffc58484bf000a10e42be819922c5065e06e82e7102a01868bc8060826704ec0598423103a080409983030fb22eac9079207092212fc0df80688267003c0dc813316561492099c1990266065c21c916504b904ee1fb813b05de1f5c0428554865b046422380dd102a0b9c0c68165083e417a124c6550ca20fc429088d082330acc17380dd023208cc321818d0bfa20545f5905e82330b8c173818d0ffe0a5c22682eb02ca1ba493183f481bb046412482e305ce065406e82b3032a063419682330c8e3de2196d2850876213c499424985ce154a08cc2e7032a1024223832d0f6626643de816504920462196c32d088e0b9c0ba801708120b8c1b083ad10560654325842307aa02ca20bca831052211441543f385ce124a1eac38f09250eb6173844702ea0b8c196840906c2124c0ca8ba9016634841c742bd860a0fcc14682bc871f07141b1808506d20fcc8b24369838a156c1b384bf20d202c40344367a40e003c28a843886c713cc8ea8238865b111c173801702ea0b8c119832d06c61a1c3428367150619ca1b3c2e7032a08cc3d587ad19f6131a0d0c13f034104ee1778d530f1a13cc26184bf010a003c834813a86c7063411985b9032a194c35f43538f8a2a3219bca8319ea2a34414432d8466065467d8233032a03d422e832d0d0e1eac3d68978865b08cc07a845d06132a0c67a88290f861d82100c7d704010bb612e878c810f0714309808685cf0da400b42df8f1a3ff412ec4bf00d108b65f38060840b0fdc42a850f104506ce4328c9d0ce5064e214842b0ed105d600b922b06cd04de00790750325033e07080df0091032e32185e90bbe174406881b2816304e42ac81750196130c002408780823434691838f016213c4116403b88f6371c288851309e610dc09c80b2802f00ec00b844f03ce0e04171845d010e033c4fb8137088e0814120c1e716a616e430481a319f61eb441586870f8a09743b4413783ce005c22780cf13ee16e4304838105c6117415982411402191c1b18cfb0f5a1b0c33e87ab12f1033e0f3922b05c6071400b844f0eb200ec1b082df140604dc3ff8a010d36213c09589ef0876125424c814505da033c3d992c085bf021c00b803b081239ec41580610f661ef44fd82498eca0922130c1390a490926036878c84831ffc01d408780761ffc00b844f03ce1d641c0840904860b8c22e8a01010e27dc2dc812b19f61eb40d1818b012a10bc55988d68347079c304836306160eb2043c1e71402102c91582e308ba))) (q (q (ReplayFast.packedGroup 6 0x82143c3171b2e08ee11d87f882eb1a4c3e2863f104e0a1a07cc6d90f861f1431f819d0bda0b4a024c175009203e2110c7a902d503e60a6822903a21dfc69080b101f205920b5c047075903e64988d21070e3dac33988d50cbe1ba478487f9006e027c25e84ab0ac61502024c17503a200943d987bd0f861f140b280b10d1605940a6822902d62c7407c83a50c8a0fac11a81f906ee3c244748787118a01220bac3a703a205d450f845f0e9a088469080b114421ba4879917d10560b1c72d82b084430e9c70587c30f8a02c43458b1d058e00b44b6417583a21dfc40a81750442067469080b1026204d452a42e78ada15bc2e741358bda37ac4988865070e19cc32f809f0ff21bd439e88e91c2a15bc09a422182ea0882139c4bf0af9088649885ed10ca0e1c31f865f04c647cc25e86ff07a9076e0ed822082eb0e9c0e8802509fa1ef43e187c502ea2954058868b1b3e05ac58e80038bea000c13941758f8a1f0c3de817508b217b436c863f05a70ba413141758f8a1f0c3de83a70efe13f4058816b06a623540b585ed163a1a2c20c825317e205d40fb42b7910e0cca138ca851892067c4e0425f82ba30120e8d0a50d620094249819d251613f40e884930bda295c1e1879d0f3624c4432838725ca19cc31f8f6f0a72032445788fb06720c4c2dd8f1703f9074624985ed0f2e1ea43d382e910ca0e1c36c92e6838f12f42f68315013e254432f81511ee107060638de0804b1ffc012814d0136063411481c70382102c1d28413016607440588d210f661e34569806d04be32a40a041d1883e05920e0c02501362c7401283af029a1e9c3d4818d0bd61ac440a85d30192220c2e741438dda1bbc05986d9070e197c06788b90c223bfa058c50f038100963ff814303a202c43588a171452103c208803114ba28e430191f3056e00920e8c0b102861ac450b803114ba28e43018a2923e600941299299024a05c417c402594ba28e440a8024828702c40e3814303a209c40188a5d1472180c51486b10ba63fec8f981510c82070412983570f523c7c13180c102e2148443982f9115640bc0da832f08d90ade0b88a8a83a3297451c86030eb229943748b4d123a1ea43d3902f09ba07444928e0e84e3050c0188a5d1472180c51486b10ba63fec8f98bbf0c8229940e0825306ae1ea478f82630182148443988ab205e0cbc233826f036907061e381c0828700c452e8a390c06161c0a182d323e6054454541439472297401886031452383c8f9835704c6030443987ef028640ba058c1c7016228643ff8a1f05ce0adc50284270b6a13043018270856f287c17382eb056e0cec1d387c30f8a05444b642eb85ce0bac15bc8290cea34845df82b714410bae4f8842b104e00b2173c4c10c063dac8f9882b058e1f1454540b18ffe02c2156c13900d102c60e380b105d6106420d8413083a102c2f682ad05ce28341e48a0685cf17b417383cb145e348428783c714621ba457f8deb0cbe0f5604f87f887970b9c2f6877f102a341c64883c91ed6348403c8915078e2954241825b09c61fdc6d689870f610f1e3ec87d7078e0dea1e4c4c104e10b9e69082e684e33dac13843c78a2a003a156c5ed0f661ef43e1882706a618fc44f88d5078e0f2450682ad140d0f263bf82e7079228bc12981f702ea177a1e4c78d0a6e2b4c315832d014a383a1e3c5ed13f20ab44f940b18ffe02c441543bd85f21ea41d6c4530fe90ade287837b1ffa0ada1bdc7d90fae0d36007813f0a490ab6260834c8163071c3de87b305d602c41568b1d05ce143c5068db90cea0cb41aacad308710cb652a8d610e6e08c40a042ad8db21f143e1837b0c7e0a1e2f6832c816317b43e186b101621b641a98287141a28bc4fc83171b720dbc1569268850f17b43e287c30cbe22e41438a0713e60c5c6ba836f18fe1fe47b8829f0c2102c62f687b306aa27e458e8ffd0a1e0adc176867507f62fb405889ca86ab1ecc1aa816b02ee3ff415b82ed0a260fec09c800f05260f2a1aac5ed0f8a1f0c00b863f06590d368f98262865b3dc413142e79ffa0adc28a8513069907067fe82b70a2a144c48340b1838202c215bc50f0aca12fc261906500d2157c09c8558855b3dc42ed8dad12990a1e2608b29070e1b64138d1f3151509be346817b17e109b62dd8f16838f1ffc0e34269861e23d418c8db51fb20c7212ec6730433030439e41c78d62205424985ed033a429410c81c7045a1fdc37582530d16219451180f900de14e4263422d8ff2004481783291c1d071e0ce81c70dd6288c519804f0049086624990a5143e295c517879b0db221941c3804f0f3a26120e3c5ed2516004481784c1055a173c2b782e9110506fe4a58a0e813f0c4c04f4125824a477a0d8c40f1a65000e00184a510c506be09c83c6832f065c50e419f87220ada0cec37b000d066e18790da832f294c2098a0a82eb0354298417184fa28e426f86890bb9058e50588931891051e28f81b0823b05840b1826c81db062c7d440dd86220ccc1ed82631efe16d458f863e81431d343d487a70ba647cc22b80c110e60282065c79703d90186163896c806713cc21c4017802e0d84171840902ea01841738033013600a415981950c9600640e3824480530acc02081c50c26213c6868029202a05c42a286a10b863e12019c2e709260b9c00b819502ea) (ReplayFast.packedGroup 6 0xf44206812718fd06a6423928504f61a6c943876c833700fc050c8ed03361fe201fc5ed000e0d7412383ab0886102c01f8a2304ca287a01fc2b3033a028452b803f13f102861e88b3121b6028415b893c832f0acc321814d18da06320b4cd09045d057e27380f6823f05ec07bc6430b9e174433b90eb15da384c07b8eef09fe0b22017c11f08861f7c0174127862e06c44bb83b5024e1d3a097c1150a4a147403440e38ca205a2055c62300be14ec04f88a0814b227c02f40918f461bac78487f9062a25442e98329222d017e2e880a50c4d009e6ea87f90156038a003c05f000e09e4414802700be001c1198229025e09e433a867b189202cc08a80910a3a0982048d065012204ba08ac5190229017e3ff805e81230244034405f804e0534003802707a604bc013800704f21ef43e287c30f6608a45b6805f0816104c20e80b302be08cc32180191b762fac0fb415f9ffa0bb41fd81ae80bf001c4168278804f1ffc013800704f2017c50e8a1f1c162884414815996961ba4343868510561fe419f82cf062225b202fc027026204bc3bf800704f22054006805f02b2057c52a88290d0e1a142ff8fe5105607a40ba86510b6e118a0bad2e505f248fc1f186b882bf20540038279025e1dfc013800d04d2017a0acc815000e09e4097877f004e003402f85ff0f7a095c52a405f9496377408540278ffe001c13c815902ea056400382790f8a1f0c3d9815f00be287c3a685ff0766177478584d90e6e083411889db001a40940fc824b049a0b1c17b802682bf001c0ac827902be05d61d9882882bf05640af89f082c70c2435e415f82b2001c13c87c50f86017c50f8cf50c7e40941314159800e09e40ac805f07f2001c134827882b3017c0978007044e09e40ac87b30e2609a488f839b1b721364506832d1ffa13f400182ed0a3a0fec4114159800e09e402f815916de27e20acc00704f21f143e1805f0bfe1ea43d387ed129e0d4c0d487d10d85052639c8b4507d5017e3ff800704f228740978a4902b220ac0cb882b0816341c4148675083a0e1c3a685ed1a420f24432805f02920bb4034851906f505660038a1d04f205643e287c30f66292438985ed0db217d431f88ef04c647cc26084bd153213b432285dd13c20e140ba4159800e09e45248a1d13ee4b641b785ed058e05d2097c4930ffe04bc00382792516058c58f8777070e19cc460815923c2088450841598f6e31248b7412f8ffe0e9c0038279155a4a2c2ff81590c8238541368a570f3a2f9c3cd83870eee2c7c33d858f03524b9445183e5019204bc0af4159800e089c9458279001a2ab441183cf20ca05642ae826d14ae1e745f38387163e19d433d81a925ca149432a80c90236057a136d28b04d317fc12bc7a9070e1ddc58f8f091fca1e52048c28d0121088618883d11d6e2ef20f9c31512a20aea0e8c09f09c1071e4828d20838319348d041438d16351a003c7ff000d04d67b9845282171d0c09a40f98b8613341394049861e17b472d8aef0dea152438540038d1631146cf88650db220b41c38002807f0c3c29c85ed0f3609a2012c18b0561001e0038357007e001c04d8a5d0e9a17b451480250d62012407c87810f521e9c08581c11e2e27b40a18a650dd22bfa0e0c5830b0a367a0a1c09b033e097c4ea410b942e026c2f68a290642280c7b88d75098e229c12b8bc081f307440038a5d007e012450b809b0bda28a401284fd0d62042c0bb84111ee2050c4f682ff01f1050e3a682fb0441042e04d874d09fa1ac46fe805f8f4e0ef2024c09b0bda28a401288e50092285c02f80f994ca03ce374863280bf1ecc32287348093285c04d85ed14520c845018f71062e064467b8a8a807f001c1ab800714ba28a40e88025007e0124501805f14ca0f7c04d874d0bda1ea43748aff09fa1ac407c82f31a7a0f940b5405f81361d342f68a29004a13f435880b101e6094c02f83bd0afe1a243c08d9f01a2160c1778f17001e27b42248bb280bf026c0bb80c505fe4b32024c02503a2001c5148a5d007e01241d3809b0e9a17b4514802509fa1ac405888f504a603cc1de86890f02367c3d4826301be1624272810d113a1c0409481f300be2dcc31240f38162026c32680c91ef500fe04d85ed11ca00fc50180f314ca1f04374809b0e9a17b447287a901f3026c2f687f91e12071c15d40f38f66026c3a6877f0e2602c432289ed05f603143aa87d2818b0544137846a807f026c01f80499e62299201fc77f0e2602c447a87d3082a0b4479540078092001c11480b3007e3122028c76b021500fe00380490f7a1ecc0a6803f02ca00943228266807f1f0c114803f0486099a01fc1e70682050c3fc4007809200940798051143e117c502874d10ca0a6c4158a850b6a0b1c205863f000e28843748b4d10720c7c3fc400790ea117c003802109fa090c0cf8bb3007e07044e140519afa031427e86b118921b6441583871ed6283c20c80790c7e1ba445d88fb084a1fe454581db00a209b2062c4fd0d62312436c8829105617b4349841b0e9a18fc43a88fb04c601442dd8f170fea276401f8461018a09c2079c049004a03e476a87c3141a478c50f87b30db20d4c52a85ed143e03cc1d490dd13c619144fc836f1ee225320eec1dd044503e63d98049004a03e422f8a051c160b1c1a982d313e2001c14342d38c8a)) (q (ReplayFast.packedGroup 6 0x295423d815e80b7014c01680b1000e215404c808d0b6a050c0108d93070200ac37489cd10ca0b1c6978673001e1e1c07780c10d16383c02d415f8a1e00c407780210056003a0a1c5b51ed60b1c339815f1b2503be287822a8133001c1fb843512be02d47c38cb5071a0e2c149823d013102c600380b114aa1ef423d8205244d02c600b80e3016205d423d89fa81c71ba443289fb1506050c07781b28163001c6c982050119014e852802d00a623b400388550162071c6c9850f01fa2832058c00710aa001c6c9879714be28445a5843512be02d4106838d0131014e050802d800e00b402990a5033e02c41b086790462014471b843f09f22bec4b240b1942e001c52e80b11bfa094c0cd89ed03f223a4071419f800e10d46838c9101c9038e50b80bd1b9a038c3fc419b94ba052c8568a17017a03440ea87f88163001c42a86b1102a143c0588031142e02f40cd8dfd069e1e9c6e68883033e46e20edcc271c6d014e029802d000e09f40e841d59dda23fa0e8c33b08ba1a2c1638b1d11e6102c4b68e370041038e4398456816f02dc00340538a1e00b4003805301c602c401881d11419038e287800710aa0f0c415840b01fa38dc07140538a1e00b40038053016200c404681d18042066e1c58231215a38dc0158965039e19fc01940538a1e00b400388550336014c0038d830902038c4f380b517fe0e34049419b800e0c443cb8f2480a7014c6c187f91466130470791f3032f030447f40538fee08b2016c02d0c82324414e805314ba3dec8dc80c901823c244a84053805a143c648864100a627e486d8ffb032e27ca029c19b00a61a2c58e8d470816341c506419b80a630ec52b4053802e05d2016c017005a014c0cd8a0314ba0744086c8f50382094c187810d0ff1074623884fd0d6220540588a171bfa00c417f834f03f21e9c6e68561110613844aa820f10f238f2018c031000d067e3828f948337014c01684fd002e1c4c0cb89f9174e05e40cd80b119ce219472d8a83136a3b0a0cdc9f9141a38bc21180210f661dac68b4197802e001c22e819704fa05d402c82c7163a339c3d987c512da13645da802082eb09f4541830f02f205d43fc4197802e02c4598808d0b6a21943fc82c702eb19cc0afc78701823d5c474415b9f3e2a6c6cb823b06a5014e01684fd0e26001c42a90a5000e056c73e805282b7436c7b58143861e05e43fc8a831e121bb432f8af90e163b0c06f8c0681fb39f400340318a2a04544dc402d805a280c52e8031061e173c2e9815b0182098c43987f8805b00b407e80e5166202340af814313f1057e00b815f13e601646c982c701de0d4a0afca9b1f3e0d4c0a4c7f90f0e04c606f8fbc81fb005c0588b31011a16d407389f30ff20b1c7b5867313f203be7848e0f0dda0862073cd47136e19d41aa402da14a039c58e8c3b01da1a2c52b802d13f9039e00b80e500a6352c6b78675011a10e456989b681cb001c42a8e7c81ab00e40f180fd036e03541c940e380421ee2003c7ff000d02ae187807d85821fe2037c31306221fdc57a80370cbe0d9438f88b921ba076a026c67d00fa1af2017c2e7005e26b201fc319061e36d40e082b9061e030470a83330c920f8c18e402f87c633f2003c02f003201bc003804d056605340178233007e059437486430ba20c8c3fc404d800e0acc0378229029a00bc119803f009a190c3d481c104a638542e784e1109a12f404f849306620f3c1e880b316863c3c0728081040501360b2864303ce005c1878539054e1ba457b801b0f5238542e783d104c6254442688b5043a406201fc00700de00bc1198229007e005c11f837901ce05cc0cf8196807f001c017806f056608cc321814d045207041298dc1009a38542e78173031a213425e803f033e08d41f582fb10da21dc89e403f829a21340f3830f007e254437784930faa1e3c13a81e1041a083c397876b046901be0178019005e003400382b3102a03bc0e0806f143a0a0450f8a211ad238542e786e9109a12f46c987a903a20c6a037c007005e0034077806f0566292427386431c2a0f5c055877f1492190c2e781c1024e19dc5ae8eef1b26038c2b38622815704c432185cf14aa070452b87b511da364c57b8aaf015615b42d88d3d02e901be017800d01de001c159813100dd047e0e0809081df03bc19d802f000e0acc389811f143e057c524411f800e03bc017871306760acc0cd8149143a0a041d986bd023e2bb20a4c7d502920acc006806f8f5207040378f0903e61fe20cdd28b05661c4c19d874d02be07040488a4c81df00bc00388150032003415980ef0336287c5248ba713f2295432184e707ae087c70a865f035f2bbc0ea87f88337094c0cd8a1d050227c451082510b9e0c3c37488871b260c6a077c0ef056506a632183d70b9e19dc8758f791dde038c4d540ef801a1c4c077419b9e1201bc3fc830f13ee190c3d4897c81df03bc093806f143a0a041d9804d0686188a037c7f704a601bc78486ed124a3d5c19a410d8f520432093c2c1149103be3fc830f13e2057c4fb402f800e00bc077893b092503be003802f029a079c18780ef06ba2d440b240ef805e124a01fc1fb07c607ba017c007007e24ec1ce83ab062200bc186403f8bda00fc003819d0566066c0d48b310ff2049c4fc8a5516fa03ba093c6ef0dda1ba451089fb141e) (ReplayFast.packedGroup 6 0x27da015c7ff008a4294022802d14a60204003802b2306014c4af864302362d72015c04514ba00b452982cb000e020402b838d01ea11740488053017a026451c805114ca02943208d2f0056003c2798d43006502963a684d70f521ba46b490251c2a173c49084bd0d06222a04cd0250131024607a845d0382190c33b87a91241015e02290a5005a011452989d51b820e04306808114ba014c05e805681030114852804514ba00b4501830f002e205404080f5059602444f6807103f22ffc3d3833101920292048c02d008a297404082cb012203d4501830f002e294c003845d072e018c50b8dfd013228e402083e1015e35a4532876b03b21ea4131820112f202fc0078c8f017206e431f8ccd01a23bea05fc92f161d026604c87f8812301140168a03002e0b2c0864081805a011452989d50c1a2974501830f002e015e063815d1ea501163ff8044809730144e44045805a015c022813b14ad01160408057008a00b4003804b00e2043c34086fa8097015c0258045012233fc003802d20fe03443cb8a9e8123015c0038045005a024402b8a8717ba0202049c0d1041a4332048c14b1422495c5f3408180ae00b45564057800e0114025838d005a11740408091141a01c42008a4901ea014402b8a2e812300b40408a4901220112040c04b008a00b400380810126006407a833b08ba16d47bf8b1f0d02311402b81f6812700b4022804b010202440038093141e05646224093963e116c07a833b08ba1c4c92b882d11e6015c0a881f681230cec003845d074e014c65b867b0f8a1f0c071882c8103012c022802d000e0204505807100320e34048846f149502460288a991b2647cc0794081805a001c02985ed0d16311459081d11495012e022833b005a001c22e804b1492272c06382510102283402983c314ae2f9c73d8b1f0d0e25b47fb809107d61fd43598dba8123014c09b4081818e0c443f283d9017d014e003843512be341c7c3829301020452025c02d00962ab4048807106fe001c22e88150f2e024c4f38bf700a620da048c04b01ba00b4889804b000e0114556811d026e1bec0488158826f001c1c583f7086a257c6588f87112245944cf8298823b444c0a582f5012203761c087c681231d347bf8b1f0b6a37f406e8091139d012e0168045000e012c038811d026e0fdc21a895f1a0e3e1c1498081025e045609f8139001e01a43c685a7022904de4e080c70285047612f89c880a71ea4124404b800e00b4022838b00a6047402540dd862237f406387e507b21e0a025c38b00a61a040878c4500960e044e6404b821e20b4622804b139a031c06e411d800e0fdc0978062821f1a040ed405384861d3419d8f0902ea01445258ddd0dd22c148798c4522fa0b3c0c58a7a80972c7c19d845d060e283c5a58c45059e1a1c4b64045808a27e40258a0d005a447c6a34045805a012c00b8b31023a01144f78dfd0b6a3dfc58f8f090f2a0f640fd8c7a808b00b402280f50096005c598811d102a014c0388db313b2116c49e8d691fca02963fc809903e1014e016804b002e2cc408e80a504862c7c5418f9f0c7e19cc32f88cf113e22e409b845b00a5029633d8d470149012e025810f14ae00b409dd11f17cd047e08f89fc821f012c00b8d6f005a0e9c0878aac8097012c4fc802d00c629241d380a4821f2c7c5418cf50c7e19cc2ff88cf00a70c3c7f287f900a61e1a025c02d00c6001c1d3845d04fa012c4fb867b161a23cc071c96d030e2bb2052c5ff0149018e00383f700c5029633d80a480972a0c003830f02f217b47b58673029204ec0718e5a808b043c022802d009502963218cf5014a0cda025cd5b166201c45058a0d13de27644e08fa1163e2a0c025412f8c863e5a087c10f025d050e0ae8836809718fc02541379b8e1c8c6cb83170846053a022c02d008a04dc6a58681028504de022812f805a444c1d38aad0d02005c003845d102a2f9c4fe89cf061e20bc3f28c17035a0aac12481a6808b00b48898017008a13f4121810f1662047409b85b505863dfc58f87bd0cbe22e457c812f223e0ec441382e51e12088a097c12f137e3c7c7778ff882b3001c22e8a0d141e1ef40ac410f805a001c1d383f7021e018e0cd8cdb02b63424351806305bd056e019834c821f444c08786430cf60aa402f8829113e0d4a087c017149227dc4e48adb061e142a022c007005a011422e8aad1a7e436c34080e79e72015a022c02d2226011400b815f021e2cc40738641026e0b0c08e87ed125104de92b883281cf00b4022815f021e039c04682c322a6127a073c02d008a057c0878017011a039c4fc825f137d04be6a38832823b29244fb815b1415043e00383f70336208c09d810f08f211f404281370c15043e0b0800707ee32d46838f870412480c245811c80c7001c1fb80630272043c09784f302d1066e003851d0a3201a4089c28d0225065e09d800682eb444c52489c915322b6c0ae85d682bf057c4e4832b1389057e6e08a991345050e4858a0a812f0fdc04b405b800e2154042805a805b17b43ff802c810f0e5c04340fd859e0722079c1970ba502c611281dd0e4502660cb8e0e80b7341c64880fc80a7001c22e8815018223a419982ab07e100b60038855005a014c02d8a5d14ca02c404c80f281631ba472d8a0280b7001c029802d10aa02c404c808d00b6)))) (q (q (ReplayFast.packedGroup 6 0x131c44484170fe906fe22e81938a9a054205ac151016a04540b3cb0501c502d65518b3102a2005c05a81830256283c5828ced0f561eb40c940b58256116a041c39701060acc220899f002601ec623907f1a5e3ab43b680b48027004c06e80e301720c443fc86e90581004e02981bf15461dc4009408382a200ac04189a902ce1e64919408382a20cec12181d5039e076463381df0f66020c6ee41dfa2aa20a488e818b251e016c12d41dd855a2dda0ecc45d09fa15342f6888d1bba11943d680570059020e32988190106077a0eac151029e046c41441cf88ba05d207fc43501fd00ce1d0803282eb04ac0ba8a0a839b043407186f1014d06fe09581bf1415071e1188be9192a21f41af41b9878a03ba0d6cb4517d20e4464a8ca882e72fec0b941a79b9a02f20cfc8651101033626684c920d22ddc7388139252203320cdc30f06e1065e04f8af6822713dc089855a832b0fa40674189863236d418e41758a9a02e20b4c67b0c8e2c34479837482cf038c08d8cb90219009679e8cb9004a2f62014c12b01dd001e003802882c3001c1ad415f800e0eea078c00701e10576003843282b7001c14a407b800e01ea00ac00700290566003838282a3001c0b3414f800e24aa0a6c007127d0526003887a8287001c1b54141800e4b8209ec00711bd04ee00382a0826f001c1424133800e0b12097c0070911049e0038e8e823f001c8c4411d800e115208dc007225d0466003828e822b001c8f44111800e486a087c007231504360038a6881ef001c0f240f3800e2802077c007032903b60038a2681cb001c4e940e3800e298a06ec00714a1033e0038a708197001c51b40c9800e101a05fc00714b502f600389ea8173001c50a40b7800e154a05accad001d02be0038311061e2854500893900f5029e00387f91b260c3c2b440998132029610082cc812f1a2c2fb8ecf012d0286003845d0d1617dc58e8ecf1f7a102c04b80d1074e00748f44099800e26ea04bc68b0bee348458e8f0901da23cc7de8353031225b2048c557011708044834081800e442a036ca930fcd018e415805b859e344202bc0771fee05aa029c12b1a6d014643281351b1a00b2020c01709020dfa019c00704663d9c0ca403184660f4c4b140238702180c4468bb9180a268c3fc84b706260c5404f870109c20fb4011402d858e0442015c0070745006e09f85571e36156a008ceb3096e0352003c7ff0056006c0088235008200b41b0801706fa05cc0038d2f00a6215405a8011029a006c41189b907fa0efc0a08033015213e40369036805b0104008814d005a004401580ef00b602cc1888b5102ca143c01884f901de003c02d80071372483c099402d80560104008802d0166016c0728c91051a182a016c01100820534028802b0622006c008802d013608d40fc8c1702e6014c0f383a70d160f3437786ed084620c46cb87c50f86033a029c0070e82215400d81c5071a126c24a82590c16073a028c011062200ac003814d003608d40fc88551f2900ae3ff80110036014c0f3814d0056010402b8050805700440a68233003608d402981e7013601041e982670116065c01540538ffe00440298493000e30e44248441107a169c1598233184a125c6e0817280a700440a680cb0022006c13380530136001c1fb812f0465011634082a31b3d006e3ff8011000e018c00d80450135006e008801b02ca1ef404083d310510206008801b02ca001c031838b029a1ba442a80b51b2602ca031c011029a006c0f380519e620592019c01102ca063420f809b005a08cc1e98ee2803702040198007071601446cd8011029602cc119814d075e0c4400d40338022124c04080330022026c0f383d30466018c045c011000e190c6a380b307ee3e5a031c06302310206003808b0902004404580810926001c0c6823107160a5c04d85eb171e34bc0e7896501de1364673408b811602dc0088493000e022c1cb81c510aa00440a683af0122143c0778031001e0c0c95540918022079c18787f9000e0a5c00b80970022026c0c685eb03ce02cc21181cd123623fa045c0110102124c0b981e7002e001c14b809b05fe022402d927b016502060088173075e3c7a020c011092500ae4b5816480371fe47f280f280231ffc01580071092006c020801111da1e846c983aa8023004402080070056006c61c8849088220f42d387b3056623dc61281ff092e022c52480811395022e1f58f5914962734040c643180901060158007052e17b400d8c391092110441e85a71f8e003c0bb8d2b0e260cec15980f71559006e015801b000e0a5c020401b803600ac00880070566117438982d90bda19d402b8aad21b634b47f2864315da06a43d489b280af001c16c8fc710921f54394827722b2003a008c00700560044022c045009b09fc0454045800e21241c582ae80230044020c02b00360284016c00707ea0ad43b6401b805600b400b8007056611742f682dd166201146e0864304a6006c02080a513f5010632183d71b823f9402680a70ec225e415383d9141d00b600b802b005a0aca008c0170056001c1598713052e0b642f68675005a00cc008876b00821d340d440418bda00b4020811f13f101062f6830f0082360c022c1270ff101069228013808204f2008c013002100ce00382d91f8e21243ea87290d4900b62f68a49021a) (q (ReplayFast.packedGroup 6 0x13476d4063a47e0bf43fa405b80020e041bf801700260acc03b806313aa016c05a8121094d016e02d80638002005c03b837f0676004c3de8063105501de159805307d1016e3d281ea80a700043a1801700261ef40298c450d2a1a4c1bf833b08ba04ac07881211056281c02d896c801f117419d8187001d000655083a70056004c358845d0002024c0518a65109e10ec05d89fb061e05ac4f289a70ff21eac676883b1a02015447780750a42236445184e113ca0c3c0d78077086231741a380df041e04a4170862a835f131c4f2875b061e36dc09182d705e23bec2fb80e19d9e092c06f896080eb01d434680e10bbe17942fb8ec282d70004009802b1542028c53280bb13f610ec4278243061e1eac3fc8ced0f5a131c0a983cf02de273423a838901b6343c2f08efb0e1d054e4a2893c8147024c345882901261a2c3d9818f150d024e0098001014627ec44682551542024c41486950d262a0c868409381260952051c00104aa2a8415983a70026117419d809310523dac415869512da0afc3cc8a5f001f0d8c8a4800f097e04fc5bb40938f662a1c7ae878f03920a342ad4001954200ac37e80130e861eb40a987ab0c9e000427080931bd6027c57b87f903e61e2c02c87db13f9024e0a9864f0f561eb426387b31542004c0ef884f04f5000622e86b100561bf41d381bb0c9e1d0c3d587ad067602ec263845709c2235c45a88f1000227b40ef8deb1dba027c3858af70506028c21780930d1219cc178821505a9024e3a1900d02462bd427585fb0e42179404989d4824719cc178816a814701d434681230a7e18aa000c64f0f5a1d0c3d5802b0176145c45984e1098e1bf412181df1bd6027c0d7800103fa019419a89d5014604848288a3883bf1ecc702884b0d1a063a0ddc64f0e861eac3d687990f7a2c1413e88290316131c22b851711ae19cc44e88f111662a0c10d82cf03be10940fe87f70de60cc419a853f102e3d920a9c2b30376054c4f687ad0e862a84009888d0f5607c42f684e103f23b746f5809f0e1624947d28e1483f30acc3d98e0510963d740bb878f001e0a3411c41bb954200ac37e80130f7a2c140fc805d037507e61d386b108ba1d0c0fbc88d0f5a2acc3de88290316235c21682cf1a22015a0ddc7ad0e8622343d58deb03e5054e009802b1542054c12187ad0e861bf43d585ed037637ac5e481f38a2e1384459809f0ff21bd449281fd066906ee15987b31c0a3d7405a81c90c82397a0a9c2430f5a1d0c22e87bd160a018c0dd8cef02a5018e3de88290316090c3d68743074e1ac422e81f11196235c17e842d0d2617b40318bc902d507663d681d883e31eb43d5888d098d07be10b91c900ba0e645e841e5888a048423a41df8e861ef458288290d2210b4234821500ae260c281872083b31d0c3de8a83039d07262ab822b001d061e1d382bf1eba25b436340bb91ee005205ac397071d019628b84e1116602ea009c0650026039406e80b501af370415940b583aa0196009845d00ca48ac0c380b5149611944fb89e120922724187812b134e4724676834b01ae034c2018ae1197a1bcc4c540b5802601940c381d9245602d40a8418780260194915802b0dfa090c0c38a4b08ca27dc4e487ab061e2bbc67687ad0a2e138426388b3039202ee0fe80bb0e15072610e8cbd0696035c42541878bfe061c041c2b30c8e020a0c3c1510486004c032922b08ba07246ee8a4b08ca27dc582830f085233b40c341c982a2019467d87ad163e485c4fd8a8319ea433a0c3c7ad02a71eac0e7406580260194055c2b30156012e325804a81570acc3239113010704ac0f2406582a20cec009845d01060dfc03887ad22aa01946ee8a4b08ca27844e488290d2637ac34a815312da33b47fb82cf0392015a041c0130aea090c0a8833b08ba04ac3d6915500ca377452584651052077c349869509fa25b416780570e3a1fdc67640138026020c07180bd06fe02ac079830f042e47241a5818703aa0acc2f68af506e61fe2055c08301ba0e340f782b3088202aa0f7c1d50107004c22e8083081207bc52589f713c2412418791c902560d2c0c3840300b907be009808303de0766159864710320f741f787ad0f321eac2ff83d703b107be204815103de3774525846513ee27848248829160a0c3c4d3842919da1c843d5880683df102405ad21713f627941878a8319da269c67a8b1f219d020e009808303de02d455141ef871a01ec5ed89031a5e08f43b68d52816b020c22082b3071a02ae58383588107004c1bf8151002601c419d845d037e3774525846513c220a458286950d2625b46c6821513061eb46f587210a06054c676805680cb11742a64013810600ac37e80b50566004c06e80ab01e5004e05a82b30106005c0158013149627dc3d5830f19da1eb427080650183192c70a81ae80cb0c3c67682b30f561eb402a88e709c21bf4301864b00ca03040d7401380260e9c05a82b30c8e17fc0f2c64f03c309ac40c879907ae1eac0ecc0550a4223e445182510b62173c7b28e1f0a7d004e05a8013056502d6041824308ba054405a814f01ba038c0798743160a0c3c215842910521a143398095197a1acc35b8e150ff21bcc39e40b588ba03d404180b501ee054400b8397048606fc6ee8a4b08ca27dc582830f0852102c67687ad039e15744c08046839f) (ReplayFast.packedGroup 6 0x1174000824300561d94002812d006e011425787ad13e626fc3ac81f10f5622345fd802d001e190415f81c8808b12bc3d6812b1662060c50389c1237a3d7c7cf8d0f0eb23dac6788bd100f219cc10688cd098e334417e8046806f0004002802b025a090c358845d09fa0a243d681f10f562234453806b091a3ebc02989be802700040158005010e04b41218713002628e4501830f0bee33b409587ad142e00dc3d581710ff2054c263805508ae23ac47c889d00ea19cc77d80df0f3204a440b8ec70c5100de0438a390bee02d45358bb903220622009c00100560014043812d0026007600e87ab05b61eb43278059058e131c1a94013800200ac0028087025a090c22e812b00261eb40f8888d016a1eac007875900a627ca007cfe302f22a0c0074013940e1d64009401d861e33b43d6801c804b044c0484013802627ba00eca8302f2009200ac1f1150605e43394007818e0a2c55c4005800a037400380f300560c3c37e801500fa0aca00ac001000e001407980dd08ba054408d8cf5163e2a0c32f8af9002a039c06540158e2613f40af8ec31cb5001e00280dd000e039406b800501ba001c000815b067611740a88b1f02362d0447981db00e20182008ce951059001e000800501ba117407a80070196182400882b3088219dc7e8873b1b5e3aa4068817b12f241fc05c801d034d004600280dd000e032c3ac814301ea11740a88b1f08d2046c7548b410e7605f43b040078002001406e871300561bf43b185ed008a033c0d482b2800b001c0558004800f001415980010e26001c00885ed0256193c04187ad13ee28b418787f90f56015422b88ef11f2227403a82450c96313c02f8f6509a212dc344853e8023000400285ed005604ac0418a0b002a41fc0748180800f001415984fd002200ac37e85ed0256193c3d6800713ee1eac72d864b0b9e0154251857680230014159800100561d8c2f6812b000e282c404801503a6022430040078c9e191c0f04005800a005c000837f029606fc551400582a211740038005032627dc4e487ad061e2a0c0bc8f6b19e20d22002c5ed000e04ac000802b02a2117403b8037139227840028a2d22ee223406382c70021010e0e88000800b00040a8802b025601dc01b80070086012c0024037800e00040a8802b0bda04ac03b8043067611740b4800503961eb458f806300da00dc47984690b724a3a036c0730d0e0a942d984ce80c72714340830a800b11743b181750422033474e85350206332c2bc8439000a0664117400782a21174003854d00c5001e2f6812b000200ac07b8151071a001c5058b4720c6074c06882371f7a3ab427a851f0966132c83482010415001e000815101ee00ac003806d01ea04ac22e809302a217b422e80f5022e0e34000802b168e418c0e982371d5a13d428f84b30e120112036c38d08ba1d8c0ba8435168e074c40880a91d5a0c942648109020a05b474e400782560004015815100ee001c4fb87ad009b0c3c54181791ed633b41a4400780020544015812b00ee03d4036824308ba01344f98759000d024e2f692570616281a03bc14b02aa282c3d98bdc80db00040a88481037e018e4fb805b83e2014e54181b2809b2a0c0bc80378f5a33ec58f8348802705e42548cef0025009613e834880271eb40f887ab001f0d4c0e7400793ee27cc2dc81a3012a0902000c00101c6004c0038025017a00dc007805b01e6085c097400f806e000401280bd01c6001c07287430026053c06788291056062c02680f308f63dac007404d87020c3c10b817f17a2034c43840378002009405e80e3000e0394009810f039a23dc0cd80f2804b0004071800701ca0e04009804d0bf60094427805b015e03cc26a87f8804b000400380e50bf6013407183810e86004c0a780cf029220a423d8f6b0316003c07980db095232f42f08949006d003e06783a701c61d0c22e833b001e0094086404d8002038c00380e5002602e4188804d039a17ec47b87f901e604bc06d8884809b000400380e501c602e4121874300261ac422e814f019e20a44158a9b1e46062c2fd8f6b00a618fc46488fb00c63dcc2dd40098ada26b2003c00101c6004c22e800706fe02f400483a7009a213c02d80af03de03ca026c009074e000400380bd01c61d0c009845d029e033c414882b03161a2c7b5805d004a01b407940098002001c05e80e3002602e40878311087a03cc8e48421067a2f4a003c00101c6004c02680090566213c02d80af000d0026026800101c6004c0a780cf001203cc414830f0d1602d457b810c80130004067802b009a038c009812101962d9c004847b1ed601b6007810c809b0004071801301720c4402680cf056601b4003c0f3000e032c577840480db23dc0e6404d800202e401580e30026013408a8b04809b090c19d812100a6032a003c397000d0006009800106c2005c026837f070227340e2807714ca213c47b844101d6016c0b78aab060a1a6c0a2806d019101de02680130002005c1bf8381139a0cec22e807703ca04ac7b58a0f01261a2c58e88f300c1024e05a81a480ef01346c540538e860024791825a809b000400b801306fe0e04026805300b627543d28a5d024228e404e905080b723dc03d405388f6016a026c00100a601341bf8017002604ac0788a17024223dc1dc404d8026000400b805306fe))) (q (q (ReplayFast.packedGroup 6 0x2bd40c880490cbd002600480ef000208a40068004802700047ae815880130014159800100561bf4003800f01c61d0c009877f023a070400b83cf07a20f8c05c844b250a056465a876d003e00240884017801e001c00280e3056604740e08af50e86004c000819d00561dfc37e833b104a005c05c844b250a05643b68177005e1fdc7cd806e802f00141598001033a0c446c9812503622bbc19986f504b9004e0718005029a04dc0998717014d003e0028007001b22a415940078002001415980ed14421eac3d6864f09c204ec22f85091ef60c9c0604005800a03bc000822902ca026c3de81f1070e24c47b58672800b000400282e300561bf400380cf14ca28a4501874307ce0c3c1a28819127a33b43d6821f0f56003427084c7197a22c433981fd042e150c78b400780020014003800f144227c4705805d0dae22340ec400f800a001c007810113f5003e1f3800105c61ef43a187ad001e2c12002c001000a033c1ab8a6514521e943a183e710321eb43d5800d0cba13846f581f3013e3b7448f400d806a0c040ab84c6800b0004002815d01da038c0a78743160a20a40c5841b1cc2042c6f581970cbd0016000819d0676001435880010f5a003451080118f56067a006c7ad0f7a1d0c582882900220f9c5cb81e90ade30040f88881108a0032008cb050e8604ac0fb400f972e15bc43f8c01166a00368be8f17128a3c4a002c00501de00040194007800204f40b3400582a20754000800d0f5a21a47b587ab11022872000c00101de041c0008005000e1f6c077400780221bf40008005056603bc11986471ef200641e980ef04663f747f287ab0f5a01544738eef09890016000809b01de0014345879903da20a43d9818e800b0004249800f000a0094003401180020462007c0010136059423d8001013600a4059816502320014077800f020e063427187450f7a005c11a80110026079c10b8720802313dc0084017988a19d405a82bd030a156c00881dd00d2079c0e1803b2119004625f836306cd003e00080ef020e13f4000809b005202cc0b287bd0232001435880ef001e08d42c080110026079c446882b08561eb40f88f6b0245004e83481dd051a39c2008c4f701f1003e15e855b01f241a4034813925620722003c001016d001600280f7000208cc04d80ef000e099c1e9849317ba003c0f381f1066d003e00080ef0ca61ecc3c7825902e60e3483f8d2f0a7a03fa003c001046603bc3298005013611741e98019000e079c018888d02c5001e077814b0aa1001600082330136485c0b24001800e001414b8000800f000400380cf001e005c020837f019604b405f8f6b01420262007c007019e117400780bd00423dac00880f302f22a0c339811d061e0b9c03f84c703ea0c6a008c007019e003c05e8f6b0042043c000802b000a1ac422e833b023a010c163801301ca044409380c70ad61904759801101962e2425b815701a9004625a875b0dfa13f43b180110f8a3fdc41582cf19b2092a008c67312da23844168e7b1056131433a810d0f6612746a9855e801f00040158007019e00143898243025a03cc187811d0ff205e44328a830ce601e446a88bb016202e4007810d0022021c05a80cb163a04c448b85308023050409781d70445003e1878db50df21cf411192c8800f00040038017001e0dfc0a583e8801f001c00b800108ba01041bf814b025a02040528e490bee2c8409580971419001e00286b10002117401586fd001e011c00889d513da17ec0958a170f5a397c67181f11e3e031c44687ab0c82229c1a88055000e06dc47380fb098a023c068849d1dde10d465180158cea157a008c047001e00143588011003a0a245908043002900760088047095e05c4021801c8023000400286b1001e011c022802b0dfa0a243d68023002200567b587ad09fa0054025403783e219ca011c7ad0512000401586fd000a1ac402c80118396061401180371792004401687c511e63fdc234882b0cea1e642d582cf139e093c0458505037a1b7457340119ed600e43d58011098e014a011c9bd13ba008c78f86d7111a1fdc2518c1703ae019202cc7ad0512117427e8763019a016c02c875b137a07c436b88a700d612347d7405989fa016202dccd91a0901667b5888d005a04d42344045808a12bc01089d91382281c3d68f6b007200443d58053098e0fbc061881902ae078a029c3530ce620ac7fb80fc80231a540084047808e014609587ab0f5a193c02a852111f2228c2f6864b048a14243cc91b91eca0c9c026ce1f0a7e1a241db4047800a071400780010d62011c4f6875b0256285c0098a03061e33bc0288a390bee01345dc81f1032219cc4848efb19ba084c34b80e080a3003c4f6875b19de0c3c3d6812b142e001435884fd03e20644026867319ee048a026c5ed000a00042bf8781010a03448c0808b0a2a0682023c00f008e01343d68051150633bc2f6802c80a30084000800505b627bc16381f106a620ac7f1840b06c6022c1b4813f00ce0e7a026c047000a003c35884fd0f5a0134025c9d708e61d6c01b4047801e0084000800500260232022c02113b21eb43ad84fd0bda00de446805080270e340e28b4703a60f048319069046e13dc0a38eac801f004c000802b001e04ac50b814b011d003e009800f05121a2c59081f111e60b1c339400f80b6) (ReplayFast.packedGroup 4 0x3b4002815517d206ac00787d509b2039405c810d014e057c2f083d103621bdc37c868901b1000e19d80070002067408e80ed0056001438986d91ed60e1c006865f0b1e19cc44b88b91156003c05e82fb1b4a000c027803900220b9c26340118db20f8c0fa846d1e26009c0da4003800a00040158007023a003400780ed070e1b647b5865f11c621e41d386fd0196000c01e876301ea2fec78f82070c8215ac05484c5093a0054777400f838e0552006c00101da001405c811f0c5e3122004c44b00f61f54009400780a20acc00383e7000a20643208009001a05440489180801b00040ce80070f5a0042004c001033a1eb400383e7103215bc0cf8194800f0004003819d19da1eb43d585211146015447c812b001204ec3cc8f7b237201347b24009800204ac50281f1000a0acc514845f10d20b1c50e835310561e642058a230036022a003c001000a00ac188830f140a27c400387390eb6276c0aa823117d206b464a835f09b20a2463c400780020c4418a83130f5a1eac44684e10a421c2c451800702761424056832709421752003c0010fee22343d687ab00aa23e418a831309c21c2c0f882b31452117c4348f6b058e00b41a980570f3212dc26d87ca800b000400282b30372002400082e3000a0acc003800f01c603cc187821f023a)) (q (ReplayFast.packedGroup 3 0x3dac1c3803680070014000819d0056001c076811d00061ce43ad8759017a032c00480cf0566004400580f302c23a0c01f810c8013001c001875b017a000408e80ed0056003407980091cb50036002800f0019000e0038001033a03b400180f3061e396c741853900263dac20c836d16de302c14f8008802700040ce800701da000c079830f0a723a0c08e802b0dfa033c159803f005d002674180050e263dac1c38c0b1822197a001c0070002067408e80ed00561bf400287130006033c15981c10352004405e82fb018a004c00480b880270f4418881b1177a11b43f281b5114a229c31f88e507290046159811d0002) (ReplayFast.packedGroup 0 0x603bc00083a1000a0a4404d40058002000c11480ef0db2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h2 h26 h42 h43 h54 h56 h58 h59 h61 h64 h120 h122 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u118 := (R u54 Z2753 54)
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
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z4075,Z875,Z875⟩,(R Z1528 u90 90),(R u42 Z2236 42)⟩,⟨⟨(R u71 Z308 71),Z3376,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1028 u5 5),Z1624,(R u43 Z2388 43)⟩,⟨⟨(R Z553 u140 140),Z3743,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1191,Z1804,(R u54 Z2548 54)⟩,⟨⟨(R u7 Z697 7),Z3977,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1391 26),(R u7 Z1962 7),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3203 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z4096,Z919,Z919⟩,Z1546,Z2280⟩,⟨⟨Z368,Z3445,Z368,Z368⟩,(R u6 Z1063 6),(R u1 Z1647 1),Z2418⟩,⟨⟨Z592,Z3897,Z592,Z592⟩,(R u26 Z1271 26),Z1837,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z735,Z3999,Z735,Z735⟩,(R Z1424 u90 90),(R u71 Z2000 71),(R u54 Z2759 54)⟩⟩,⟨⟨⟨Z187,(R Z3261 u125 125),Z187,Z187⟩,⟨Z950,Z4135,Z950,Z950⟩,Z1567,Z2329⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3519,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u7 Z1113 7),(R u42 Z1707 42),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z625,Z3936,Z625,Z625⟩,Z1334,(R Z1876 u5 5),Z2651⟩,⟨⟨Z778,Z4018,Z778,Z778⟩,Z1462,Z2042,(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3317,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z990,Z4155,Z990,Z990⟩,Z1592,Z2357⟩,⟨⟨(R u43 Z493 43),Z3633,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u71 Z1150 71),Z1752,Z2484⟩,⟨⟨(R u70 Z661 70),Z3955,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u6 Z1912 6),Z2675⟩,⟨⟨(R Z814 u145 145),Z4040,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1491,(R (R (R u43 (R Z2194 u41 41) 43) u59 59) u171 171),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3091 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z896 u90 90),Z4081,(R Z896 u90 90),(R Z896 u90 90)⟩,(R Z1533 u90 90),Z2240⟩,⟨⟨(R u71 Z312 71),Z3384,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1035,Z1629,(R u43 Z2393 43)⟩,⟨⟨Z560,Z3752,Z560,Z560⟩,(R Z1213 u120 120),(R Z1823 u164 164),(R u122 Z2581 122)⟩,⟨⟨(R u7 Z704 7),Z3981,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1395,(R u7 Z1971 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4101,Z926,Z926⟩,Z1552,(R (R (R Z2301 u41 41) u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),Z3471,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u54 (R u6 Z1073 6) 54),(R u1 Z1659 1),(R Z2430 u107 107)⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1277 26),Z1844,Z2630⟩,⟨⟨Z749,Z4003,Z749,Z749⟩,Z1431,Z2005,(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3294,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z972 u148 148),Z4140,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1572,(R u42 Z2334 42)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3545,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u7 Z1122 7),Z1722,Z2466⟩,⟨⟨Z633,Z3941,Z633,Z633⟩,(R (R Z1345 u59 59) u155 155),Z1883,Z2655⟩,⟨⟨Z787,Z4024,Z787,Z787⟩,(R Z1478 u125 125),(R Z2062 u120 120),Z2819⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3321,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4160,Z998,Z998⟩,(R (R Z1611 u64 64) u160 160),Z2365⟩,⟨⟨Z506,Z3642,Z506,Z506⟩,(R u71 Z1156 71),(R u43 Z1760 43),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z670 70),Z3963,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1379 26),(R u54 (R u6 Z1921 6) 54),Z2682⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4045,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1496,(R u43 (R u42 Z2224 42) 43),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z4085,Z902,Z902⟩,Z1537,Z2266⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3390,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1043,Z1634,Z2398⟩,⟨⟨Z575,Z3769,Z575,Z575⟩,(R u57 (R u26 Z1223 26) 57),Z1827,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z720 71),Z3987,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1409,(R u7 Z1977 7),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z4107,Z933,Z933⟩,Z1558,Z2311⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),(R u65 Z1679 65),Z2435⟩,⟨⟨Z609,Z3914,Z609,Z609⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1849,(R Z2643 u113 113)⟩,⟨⟨Z758,Z4009,Z758,Z758⟩,(R Z1449 u157 157),(R u56 Z2019 56),(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u148 148),Z4145,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1578,(R u42 Z2340 42)⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,(R u7 Z1129 7),Z1742,Z2470⟩,⟨⟨(R u6 Z642 6),Z3945,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1353,Z1890,(R u56 Z2660 56)⟩,⟨⟨(R u1 Z795 1),Z4029,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1482 26),(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z2824⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3327,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z4167,Z1002,Z1002⟩,Z1615,(R Z2380 u106 106)⟩,⟨⟨(R Z525 u107 107),Z3661,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u56 Z1170 56),Z1775,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z677 70),Z3967,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1383,(R u70 Z1935 70),Z2689⟩,⟨⟨(R u26 Z850 26),Z4064,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1505,(R u43 Z2228 43),(R u56 (R u54 Z2872 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z4090,Z909,Z909⟩,Z1541,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3427,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1053 u69 69),Z1638,Z2410⟩,⟨⟨Z579,Z3825,Z579,Z579⟩,(R u57 Z1231 57),Z1831,Z2613⟩,⟨⟨(R u71 Z727 71),Z3991,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,(R u71 Z1993 71),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨⟨Z161,Z3257,Z161,Z161⟩,⟨Z942,Z4112,Z942,Z942⟩,Z1563,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z421,Z3501,Z421,Z421⟩,(R u70 Z1097 70),Z1696,Z2444⟩,⟨⟨Z616,Z3926,Z616,Z616⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1860,Z2647⟩,⟨⟨Z771,Z4013,Z771,Z771⟩,(R (R Z1453 u61 61) u157 157),(R u56 Z2028 56),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3311 u120 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z4150,Z984,Z984⟩,Z1585,Z2345⟩,⟨⟨(R u43 Z481 43),Z3610,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1142 71),Z1746,Z2478⟩,⟨⟨(R u6 Z650 6),Z3951,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1371 u89 89) u123 123),(R Z1901 u69 69),(R u56 Z2664 56)⟩,⟨⟨(R u1 Z804 1),Z4034,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1486 26),(R u43 Z2177 43),Z2845⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3353,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1019,Z1620,Z2384⟩,⟨⟨Z530,Z3670,Z530,Z530⟩,(R u56 Z1178 56),(R Z1797 u107 107),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z688 7),Z3973,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1387 26),(R u70 Z1946 70),(R Z2696 u120 120)⟩,⟨⟨(R u26 Z860 26),Z4070,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1516,(R u43 Z2232 43),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4076,Z878,Z878⟩,(R Z1529 u90 90),(R u42 Z2237 42)⟩,⟨⟨(R u71 Z309 71),Z3378,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1029 u5 5),Z1626,(R u43 Z2389 43)⟩,⟨⟨Z557,Z3746,Z557,Z557⟩,Z1194,Z1806,Z2551⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,(R u7 Z1965 7),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3208 u118 118) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z4097,Z921,Z921⟩,Z1547,(R (R (R Z2297 u41 41) u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u54 (R u6 Z1067 6) 54),(R u1 Z1650 1),Z2422⟩,⟨⟨Z593,Z3898,Z593,Z593⟩,(R u26 Z1272 26),Z1839,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,(R Z1425 u90 90),(R u71 Z2002 71),(R u54 Z2760 54)⟩⟩,⟨⟨⟨Z188,(R (R Z3263 u123 123) u125 125),Z188,Z188⟩,⟨Z951,Z4137,Z951,Z951⟩,Z1569,(R u42 Z2330 42)⟩,⟨⟨(R u26 Z433 26),Z3521,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u7 Z1116 7),(R u42 Z1710 42),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1336,Z1879,(R u56 Z2652 56)⟩,⟨⟨Z781,Z4019,Z781,Z781⟩,Z1468,Z2048,(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3318,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4156,Z992,Z992⟩,Z1595,Z2358⟩,⟨⟨Z495,Z3635,Z495,Z495⟩,(R u71 Z1152 71),(R u43 Z1754 43),Z2485⟩,⟨⟨(R u70 Z664 70),Z3956,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1376 26),(R u54 (R u6 Z1915 6) 54),Z2676⟩,⟨⟨(R u65 Z821 65),Z4041,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1492 26),(R (R (R u43 Z2195 43) u59 59) u171 171),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3092 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z897 u90 90),Z4082,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1534,Z2241⟩,⟨⟨(R u71 Z313 71),Z3385,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1037,Z1631,(R u43 Z2394 43)⟩,⟨⟨Z561,Z3756,Z561,Z561⟩,(R Z1214 u120 120),(R Z1824 u164 164),(R u122 Z2582 122)⟩,⟨⟨(R u7 Z706 7),Z3982,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1406,(R u7 Z1973 7),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4104,Z928,Z928⟩,Z1553,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨(R u1 Z382 1),Z3472,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1074 6),(R (R Z1661 u41 41) u161 161),(R Z2431 u107 107)⟩,⟨⟨(R Z602 u5 5),Z3906,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1281 26),Z1846,Z2639⟩,⟨⟨Z751,Z4004,Z751,Z751⟩,Z1433,Z2011,(R u56 (R u54 Z2767 54) 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3296,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u148 148),Z4141,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1573,(R u42 Z2335 42)⟩,⟨⟨Z448,Z3546,Z448,Z448⟩,(R u7 Z1124 7),Z1725,Z2467⟩,⟨⟨(R u6 Z635 6),Z3942,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1346 u59 59) u155 155),Z1884,Z2656⟩,⟨⟨Z789,Z4025,Z789,Z789⟩,(R (R Z1479 u89 89) u125 125),(R Z2063 u120 120),Z2820⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3322,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4161,Z999,Z999⟩,(R (R Z1612 u64 64) u160 160),Z2369⟩,⟨⟨Z512,Z3644,Z512,Z512⟩,Z1158,(R u43 Z1763 43),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z673 70),Z3964,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1380,(R u6 Z1923 6),Z2683⟩,⟨⟨Z845,Z4046,Z845,Z845⟩,Z1497,(R u43 (R u42 Z2225 42) 43),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3103 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z4087,Z903,Z903⟩,Z1538,Z2267⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3422,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1045,Z1635,(R u43 Z2399 43)⟩,⟨⟨Z576,Z3773,Z576,Z576⟩,(R u57 (R u26 Z1225 26) 57),Z1828,Z2594⟩,⟨⟨(R u71 Z721 71),Z3988,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1410,(R u7 Z1978 7),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3245,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4108,Z935,Z935⟩,Z1560,Z2317⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),(R (R Z1687 u105 105) u113 113),Z2437⟩,⟨⟨Z610,Z3916,Z610,Z610⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z760,Z4010,Z760,Z760⟩,(R (R Z1450 u61 61) u157 157),Z2022,Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3303,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z4146,Z978,Z978⟩,Z1579,(R u42 Z2341 42)⟩,⟨⟨Z477,Z3603,Z477,Z477⟩,(R u7 Z1130 7),(R Z1743 u106 106),Z2471⟩,⟨⟨(R u6 Z644 6),Z3946,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,Z1892,Z2661⟩,⟨⟨(R u1 Z798 1),Z4030,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z2832⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3328,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1003,Z1616,(R Z2381 u106 106)⟩,⟨⟨(R Z526 u107 107),Z3663,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u56 Z1172 56),Z1778,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z679 70),Z3968,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1384,(R u70 Z1938 70),Z2693⟩,⟨⟨(R u26 Z854 26),Z4065,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1509,(R u43 Z2229 43),(R u56 (R u54 Z2875 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3196 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z4093,Z911,Z911⟩,Z1543,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3430,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1055 u69 69),Z1639,Z2411⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,(R u57 Z1232 57),Z1832,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3992,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,(R u71 Z1994 71),(R u56 (R u54 Z2756 54) 56)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R Z3258 u123 123) u125 125),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z945,Z4132,Z945,Z945⟩,Z1564,(R Z2326 u125 125)⟩,⟨⟨(R u26 Z424 26),Z3505,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u70 Z1100 70),(R u42 Z1698 42),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z618,Z3928,Z618,Z618⟩,Z1322,Z1869,(R u56 Z2648 56)⟩,⟨⟨Z772,Z4014,Z772,Z772⟩,(R (R Z1454 u61 61) u157 157),Z2033,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3312 u120 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z4151,Z985,Z985⟩,Z1586,(R u42 Z2346 42)⟩,⟨⟨(R u43 Z484 43),Z3611,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u71 Z1144 71),(R u43 Z1748 43),Z2481⟩,⟨⟨(R u6 Z651 6),Z3952,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1372 u89 89) u123 123),(R Z1902 u69 69),(R u56 Z2665 56)⟩,⟨⟨(R u1 Z806 1),Z4035,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1487 26),(R u43 Z2188 43),Z2846⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3372,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1022,Z1621,Z2385⟩,⟨⟨(R Z550 u140 140),Z3689,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u56 Z1181 56),(R Z1798 u107 107),Z2511⟩,⟨⟨(R u7 Z691 7),Z3974,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1388 26),(R u70 Z1949 70),(R Z2698 u120 120)⟩,⟨⟨(R u26 Z863 26),Z4071,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1517,(R u43 Z2233 43),(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u122 Z3089 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z4077,Z884,Z884⟩,(R Z1530 u90 90),(R u42 Z2238 42)⟩,⟨⟨(R u71 Z310 71),Z3380,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1032,Z1627,Z2390⟩,⟨⟨Z558,Z3749,Z558,Z558⟩,Z1200,Z1812,(R u54 Z2560 54)⟩,⟨⟨(R u7 Z701 7),Z3979,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1393,(R u7 Z1967 7),(R u54 Z2707 54)⟩⟩,⟨⟨⟨Z88,Z3211,Z88,Z88⟩,⟨Z924,Z4099,Z924,Z924⟩,Z1549,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3469,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1069 6),(R u1 Z1653 1),Z2424⟩,⟨⟨Z596,Z3901,Z596,Z596⟩,(R u26 Z1274 26),Z1841,Z2626⟩,⟨⟨Z745,Z4001,Z745,Z745⟩,(R Z1427 u90 90),(R u71 Z2003 71),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨⟨Z189,Z3291,Z189,Z189⟩,⟨Z952,Z4138,Z952,Z952⟩,Z1570,Z2331⟩,⟨⟨(R u42 Z434 42),Z3522,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1118 7),(R Z1716 u2 2),Z2462⟩,⟨⟨(R Z628 u69 69),Z3939,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1339,Z1880,(R u56 Z2653 56)⟩,⟨⟨Z784,Z4020,Z784,Z784⟩,(R (R Z1476 u89 89) u125 125),(R Z2060 u120 120),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3319,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4157,Z995,Z995⟩,(R (R Z1609 u64 64) u160 160),Z2359⟩,⟨⟨Z501,Z3637,Z501,Z501⟩,(R u71 Z1153 71),(R u43 Z1757 43),Z2486⟩,⟨⟨(R u70 Z667 70),Z3961,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1377 26),(R u6 Z1918 6),Z2677⟩,⟨⟨(R u65 Z824 65),Z4042,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1493 26),(R (R (R u43 (R Z2196 u41 41) 43) u59 59) u171 171),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3093 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4083,Z898,Z898⟩,Z1535,Z2242⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3386,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1039,Z1632,(R u43 Z2395 43)⟩,⟨⟨Z563,Z3757,Z563,Z563⟩,(R Z1215 u120 120),(R Z1825 u164 164),Z2583⟩,⟨⟨(R u71 Z714 71),Z3985,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1407,(R u7 Z1974 7),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z4105,Z929,Z929⟩,Z1555,Z2304⟩,⟨⟨(R u1 Z385 1),Z3488,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u54 (R u6 Z1076 6) 54),(R u65 Z1670 65),(R Z2433 u107 107)⟩,⟨⟨(R Z604 u5 5),Z3910,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1283 26),Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z752,Z4005,Z752,Z752⟩,Z1439,Z2016,(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3297,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u148 148),Z4142,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1575,(R u42 Z2336 42)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3550,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u7 Z1126 7),Z1731,Z2468⟩,⟨⟨(R u6 Z638 6),Z3943,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1347 u59 59) u155 155),Z1886,(R u56 Z2658 56)⟩,⟨⟨Z791,Z4026,Z791,Z791⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2135 42),Z2821⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3323,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4165,Z1000,Z1000⟩,(R (R Z1613 u64 64) u160 160),Z2371⟩,⟨⟨Z521,Z3645,Z521,Z521⟩,Z1163,Z1769,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z674 70),Z3965,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1381,(R u54 (R u6 Z1924 6) 54),Z2687⟩,⟨⟨(R u26 Z847 26),Z4047,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1499 26),(R u43 (R u42 Z2226 42) 43),(R u56 (R u54 Z2862 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z4088,Z905,Z905⟩,Z1539,Z2268⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3424,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1048,Z1636,(R u43 Z2401 43)⟩,⟨⟨Z577,Z3816,Z577,Z577⟩,(R u57 (R u26 Z1226 26) 57),Z1829,Z2606⟩,⟨⟨(R u71 Z723 71),Z3989,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1411,(R u71 Z1988 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z4110,Z937,Z937⟩,Z1561,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3498,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),Z1693,Z2439⟩,⟨⟨Z612,Z3922,Z612,Z612⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1851,(R Z2645 u123 123)⟩,⟨⟨Z761,Z4011,Z761,Z761⟩,(R (R Z1451 u61 61) u157 157),(R u56 Z2023 56),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3306,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z979,Z4147,Z979,Z979⟩,Z1581,(R u42 Z2342 42)⟩,⟨⟨(R u43 Z478 43),Z3606,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1132 u151 151),(R Z1744 u106 106),Z2476⟩,⟨⟨(R u6 Z647 6),Z3949,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1365,Z1895,Z2662⟩,⟨⟨(R u1 Z800 1),Z4031,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1484,(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170),Z2843⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3351,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1004,Z1617,Z2382⟩,⟨⟨Z527,Z3665,Z527,Z527⟩,Z1174,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z682,Z3969,Z682,Z682⟩,Z1385,(R u70 Z1940 70),(R Z2694 u120 120)⟩,⟨⟨(R u26 Z856 26),Z4068,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1510,(R u43 Z2230 43),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3197 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z4094,Z913,Z913⟩,Z1544,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3441,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1057,Z1640,Z2412⟩,⟨⟨Z586,Z3866,Z586,Z586⟩,(R u57 Z1234 57),Z1834,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R u71 Z1997 71),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z3259 u123 123) u125 125),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z947,Z4133,Z947,Z947⟩,Z1565,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u42 Z425 42),Z3506,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1105 u118 118),(R u42 Z1701 42),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z619,Z3930,Z619,Z619⟩,Z1328,(R Z1874 u5 5),Z2649⟩,⟨⟨Z775,Z4015,Z775,Z775⟩,Z1456,Z2038,(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3315 u120 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4152,Z986,Z986⟩,Z1587,(R u42 Z2348 42)⟩,⟨⟨(R u43 Z487 43),Z3613,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u71 Z1146 71),Z1749,Z2482⟩,⟨⟨(R u6 Z653 6),Z3953,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1373 u123 123),Z1905,(R u56 Z2666 56)⟩,⟨⟨(R u1 Z808 1),Z4036,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u26 Z1488 26),(R (R (R u43 (R Z2191 u41 41) 43) u59 59) u171 171),Z2847⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3373,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1025 u5 5),Z1622,Z2386⟩,⟨⟨(R Z551 u140 140),Z3690,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1184,Z1799,Z2541⟩,⟨⟨(R u7 Z694 7),Z3975,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1389 26),(R Z1952 u118 118),(R Z2699 u120 120)⟩,⟨⟨(R Z868 u2 2),Z4072,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1522,(R u42 Z2234 42),(R u122 (R u121 Z2974 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u122 Z3090 122),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z892 u90 90),Z4078,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1532 u90 90),(R u42 Z2239 42)⟩,⟨⟨(R u71 Z311 71),Z3382,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1034,Z1628,Z2392⟩,⟨⟨Z559,Z3750,Z559,Z559⟩,(R Z1212 u120 120),(R Z1820 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3980,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1394,(R u7 Z1968 7),Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3231,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z4100,Z925,Z925⟩,Z1550,(R (R (R Z2299 u41 41) u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3470,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1071 6),(R u1 Z1656 1),(R Z2429 u107 107)⟩,⟨⟨Z599,Z3902,Z599,Z599⟩,(R u26 Z1275 26),Z1842,Z2627⟩,⟨⟨Z746,Z4002,Z746,Z746⟩,Z1428,(R u71 Z2004 71),(R u56 (R u54 Z2765 54) 56)⟩⟩,⟨⟨⟨Z190,Z3293,Z190,Z190⟩,⟨Z963,Z4139,Z963,Z963⟩,Z1571,Z2332⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3524,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u7 Z1120 7),Z1720,Z2464⟩,⟨⟨(R Z630 u69 69),Z3940,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1344 u59 59) u155 155),Z1881,(R u56 Z2654 56)⟩,⟨⟨Z786,Z4023,Z786,Z786⟩,(R (R Z1477 u89 89) u125 125),(R Z2061 u120 120),Z2817⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3320,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4159,Z996,Z996⟩,(R (R Z1610 u64 64) u160 160),Z2363⟩,⟨⟨Z503,Z3641,Z503,Z503⟩,(R u71 Z1155 71),Z1758,Z2487⟩,⟨⟨(R u70 Z668 70),Z3962,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1378 26),(R u6 Z1920 6),Z2681⟩,⟨⟨(R u65 Z830 65),Z4043,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1494 26),Z2223,(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3094 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z4084,Z900,Z900⟩,Z1536,Z2243⟩,⟨⟨Z315,Z3388,Z315,Z315⟩,Z1041,Z1633,Z2396⟩,⟨⟨Z574,Z3767,Z574,Z574⟩,(R u57 (R u26 Z1220 26) 57),Z1826,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z717 71),Z3986,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1408,(R u7 Z1976 7),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z4106,Z931,Z931⟩,Z1557,Z2306⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3489,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u54 (R u6 Z1077 6) 54),(R u65 Z1673 65),(R Z2434 u107 107)⟩,⟨⟨(R Z606 u5 5),Z3912,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u26 Z1286 26),Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z755,Z4006,Z755,Z755⟩,Z1440,(R u56 Z2017 56),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3300,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u148 148),Z4144,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1576,Z2339⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3598,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u7 Z1127 7),(R Z1741 u106 106),Z2469⟩,⟨⟨(R u6 Z641 6),Z3944,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1348 u59 59) u155 155),Z1889,(R u56 Z2659 56)⟩,⟨⟨Z792,Z4027,Z792,Z792⟩,Z1481,(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z2823⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3325,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4166,Z1001,Z1001⟩,Z1614,(R Z2377 u106 106)⟩,⟨⟨(R Z522 u107 107),Z3651,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1168,Z1773,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3966,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1382,(R u54 (R u6 Z1925 6) 54),Z2688⟩,⟨⟨Z849,Z4063,Z849,Z849⟩,(R u26 Z1500 26),(R u43 (R u42 Z2227 42) 43),(R u56 (R u54 Z2863 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u54 Z3178 54),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4089,Z907,Z907⟩,Z1540,Z2269⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3425,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1051 u69 69),Z1637,Z2406⟩,⟨⟨Z578,Z3823,Z578,Z578⟩,(R u57 Z1229 57),Z1830,Z2610⟩,⟨⟨(R u71 Z726 71),Z3990,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,(R u71 Z1991 71),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨⟨Z141,Z3247,Z141,Z141⟩,⟨Z939,Z4111,Z939,Z939⟩,Z1562,(R Z2324 u105 105)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3500,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1095 70),(R u42 Z1695 42),Z2440⟩,⟨⟨Z613,Z3924,Z613,Z613⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z763,Z4012,Z763,Z763⟩,(R (R Z1452 u61 61) u157 157),(R u56 Z2025 56),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3309,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z4148,Z981,Z981⟩,Z1584,Z2343⟩,⟨⟨Z480,Z3608,Z480,Z480⟩,(R u71 Z1139 71),(R Z1745 u106 106),Z2477⟩,⟨⟨(R u6 Z648 6),Z3950,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1370 u89 89) u123 123),(R Z1900 u69 69),Z2663⟩,⟨⟨(R u1 Z802 1),Z4033,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2844⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3352,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1013,Z1619,(R u43 Z2383 43)⟩,⟨⟨Z528,Z3666,Z528,Z528⟩,(R u56 Z1176 56),(R Z1794 u107 107),(R u57 Z2505 57)⟩,⟨⟨Z686,Z3970,Z686,Z686⟩,(R u26 Z1386 26),(R u70 Z1944 70),(R Z2695 u120 120)⟩,⟨⟨Z858,Z4069,Z858,Z858⟩,Z1511,(R u43 Z2231 43),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3200,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z4095,Z916,Z916⟩,Z1545,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3443,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1060 6),(R u1 Z1644 1),Z2416⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,(R u57 Z1235 57),Z1835,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1423 u90 90),(R u71 Z1999 71),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z3260 u123 123) u125 125),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z949,Z4134,Z949,Z949⟩,Z1566,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u42 Z428 42),Z3517,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1110,(R u42 Z1704 42),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,Z1333,(R Z1875 u5 5),Z2650⟩,⟨⟨Z777,Z4017,Z777,Z777⟩,Z1457,Z2039,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3316 u120 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z4153,Z987,Z987⟩,Z1590,Z2353⟩,⟨⟨(R u43 Z490 43),Z3632,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u71 Z1148 71),(R u43 Z1751 43),Z2483⟩,⟨⟨(R Z656 u142 142),Z3954,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1909 6),Z2667⟩,⟨⟨(R u1 Z811 1),Z4039,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R (R (R u43 (R Z2193 u41 41) 43) u59 59) u171 171),Z2849⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3375,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1027 u5 5),Z1623,(R u43 Z2387 43)⟩,⟨⟨(R Z552 u140 140),Z3696,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1190,Z1800,(R u54 Z2547 54)⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1390 26),Z1958,Z2700⟩,⟨⟨Z872,Z4074,Z872,Z872⟩,Z1523,(R u42 Z2235 42),(R u122 (R u121 Z2977 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
