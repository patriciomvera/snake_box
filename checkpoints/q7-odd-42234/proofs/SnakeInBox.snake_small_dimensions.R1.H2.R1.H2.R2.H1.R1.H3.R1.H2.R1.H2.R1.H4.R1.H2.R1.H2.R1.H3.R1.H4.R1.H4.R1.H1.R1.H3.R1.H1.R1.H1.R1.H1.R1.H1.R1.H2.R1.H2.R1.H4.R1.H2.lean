import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2457864 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (lf 483379) (lf 69825364451407) (lf 3293455)) (node (lf 1450129) (lf 106115557187741) (lf 1908841) (lf 3457381)) (node (lf 14966579355) (lf 56629748359235) (lf 16980484325) (lf 1089620)) (node (lf 1384489) (lf 8781650092566125297862) (lf 208915598770236) (lf 1187930))) (node (node (node (lf 73735) (lf 128656283091016) (lf 73735) (lf 73735)) (lf 4228276263) (lf 123710025212121) (lf 3309867)) (node (lf 98966248267908) (lf 1564735) (lf 15638257865) (lf 3359091)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 13503516619794991923246) (lf 17046741118)) (node (lf 129205167055019) (lf 186922681532436) (lf 141304358756543) (lf 98966247473176))) (node (node (node (lf 630801) (lf 16643981402) (lf 630801) (lf 630801)) (lf 8120606745) (lf 7181492323) (lf 3195205)) (node (lf 10604478619) (lf 140200551866543) (lf 61030211084387) (lf 3391869)) (node (lf 55528088969251) (lf 7315529805) (lf 140203773452463) (lf 1106004)) (node (lf 15906250925) (lf 136903761928345) (lf 141304224751809) (lf 109962437656616))) (node (node (node (lf 9961593105864873607174) (lf 138553901154406) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738222026797) (lf 129757943210148) (lf 3424597)) (node (lf 14832378013) (lf 1153027620096835744) (lf 1941613) (lf 1106053)) (node (lf 8412490009117514285188) (lf 6376005711) (lf 1153052362329948336) (lf 17046757502)) (node (lf 12819226791) (lf 53332555767837) (lf 3416479) (lf 125356405981236)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 3959840787) (lf 15101321375) (lf 3162395)) (node (lf 3422773267) (lf 139100906021045) (lf 66527500755017) (lf 3457383)) (node (lf 1318945) (lf 127007486189767) (lf 16980484269) (lf 15033475168)) (node (lf 8560081976655523119240) (lf 12396576851988690042896) (lf 139104127525053) (lf 15302008932))) (node (node (node (lf 1122439) (lf 737364) (lf 1122439) (lf 1122439)) (lf 434201) (lf 141302345474265) (lf 3408183)) (node (lf 86871620378758) (lf 69823350956079) (lf 128108608430249) (lf 3506547)) (node (lf 8265006124671624773776) (lf 8560262142083443753096) (lf 16040943791) (lf 10201653272)) (node (lf 1053944579064430763) (lf 1777863) (lf 1153061708313116862) (lf 10201235480))) (node (node (node (lf 1417361) (lf 126458870415456) (lf 1417361) (lf 1417361)) (lf 8120508441) (lf 1876069) (lf 3490121)) (node (lf 4093878299) (lf 1144019321196232862) (lf 59930565173291) (lf 3506557)) (node (lf 55528894341157) (lf 14027432139) (lf 16040960209) (lf 15033491552)) (node (lf 1433647) (lf 1558297154224209946) (lf 17249018081) (lf 125355600674856))) (node (node (node (lf 1302663) (lf 139653681234026) (lf 1302663) (lf 1302663)) (lf 33539064504349) (lf 1892455) (lf 3391835)) (node (lf 8117414157133615939732) (lf 1613893) (lf 68726792478797) (lf 10201636888)) (node (lf 56628003282983) (lf 7449731147) (lf 24831082546) (lf 11275477032)) (node (lf 26941189365801) (lf 68725718556701) (lf 3383707) (lf 138550545711156)))) (node (node (node (node (lf 172037) (lf 136352327729216) (lf 172037) (lf 172037)) (lf 4094074917) (lf 17114587295) (lf 3178785)) (node (lf 46732801122323) (lf 106115557138589) (lf 66527500738601) (lf 3441003)) (node (lf 53330676293661) (lf 1646665) (lf 1957999) (lf 15436128358)) (node (lf 1400875) (lf 15101206735) (lf 139104060407996) (lf 15704662122))) (node (node (node (lf 40134926082057) (lf 15704342612) (lf 40134926082057) (lf 40134926082057)) (lf 991297) (lf 9445746397716005191840) (lf 3391803)) (node (lf 972865490711134344) (lf 69823216705567) (lf 136904835899593) (lf 3408249)) (node (lf 6644080675) (lf 58829979607107) (lf 17114718415) (lf 12080701492)) (node (lf 7315234853) (lf 16711950553) (lf 141304359002305) (lf 126454038577176))) (node (node (node (lf 1679517) (lf 139653010145376) (lf 1679517) (lf 1679517)) (lf 11584825526706189451290) (lf 55531981545509) (lf 3342667)) (node (lf 6241361941) (lf 106115691421873) (lf 13355938164705535475754) (lf 3408255)) (node (lf 125905424130211) (lf 14027432133) (lf 17248919785) (lf 15436144742)) (node (lf 7449600047) (lf 68725987057755) (lf 9482770506747171569856) (lf 138549740404776))) (node (node (lf 1695903) (lf 68723839311925) (lf 13208364209366475784230) (lf 3375457)) (node (lf 4228128799) (lf 55530505183301) (lf 13429720636300764741676) (lf 12080685108)) (node (lf 96218610196643) (lf 14966989007) (lf 140754200363224) (lf 12483436602)) (node (lf 106114751766697) (lf 123160135041180) (lf 3244301) (lf 12482936890)))) (node (node (node (node (lf 1220741) (lf 13422510152) (lf 1220741) (lf 1220741)) (lf 12148048020) (lf 1585320401457348640) (lf 3227941)) (node (lf 83417800140907063963435012) (lf 139100905971885) (lf 136904835916005) (lf 3342701)) (node (lf 106113677910169) (lf 114912455614661) (lf 69826438324303) (lf 16644087928)) (node (lf 58827831861283) (lf 15101206729) (lf 210015244632126) (lf 16912621692))) (node (node (node (lf 7379382255801213173892) (lf 15033172058) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4362510377) (lf 6913040483) (lf 3277117)) (node (lf 50031738740763) (lf 106115691405471) (lf 16712016041) (lf 3506553)) (node (lf 11476967587) (lf 1679437) (lf 131407411994799) (lf 12886007872)) (node (lf 11611234469) (lf 16711884953) (lf 17249067233) (lf 139648178307096))) (node (node (node (lf 385041) (lf 138553766936676) (lf 385041) (lf 385041)) (lf 104466222637210) (lf 13134550210374361710628) (lf 3260753)) (node (lf 12684861595) (lf 1153027620231151792) (lf 130857723322538) (lf 3539327)) (node (lf 125905692598437) (lf 15906480325) (lf 17248919729) (lf 16644104312)) (node (lf 16040468655) (lf 51133398294557) (lf 3219847) (lf 109963242962996))) (node (node (lf 270353) (lf 68723570810909) (lf 1071984270166769830) (lf 3514795)) (node (lf 10805829783) (lf 125907840344261) (lf 15906726061) (lf 12885991488)) (node (lf 783718705347707014) (lf 16040714443) (lf 140754200363224) (lf 13422960712)) (node (lf 7084346957107568115856) (lf 69825498701915) (lf 3162383) (lf 126456320278586))))) (node (node (node (node (node (lf 548883) (lf 109964048269376) (lf 548883) (lf 548883)) (lf 417827) (lf 69825364451359) (lf 3326223)) (node (lf 1712273) (lf 139101174472891) (lf 66527500755045) (lf 3359079)) (node (lf 12819095703) (lf 56630151028807) (lf 15906676941) (lf 737285)) (node (lf 97318121824421) (lf 1712209) (lf 208915598639164) (lf 15033171985))) (node (node (node (lf 188423) (lf 136352864600136) (lf 188423) (lf 188423)) (lf 1396149972701069334) (lf 141302345490653) (lf 3522861)) (node (lf 98966516703364) (lf 4362592315) (lf 15638257833) (lf 3391859)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 16040943847) (lf 1105937)) (node (lf 129205167022243) (lf 1531274456545656852) (lf 140754603065566) (lf 102264782405656))) (node (node (node (lf 630813) (lf 16912449626) (lf 630813) (lf 630813)) (lf 4362412057) (lf 6913024035) (lf 3342661)) (node (lf 1286173) (lf 140200551866527) (lf 61030211084363) (lf 3416479)) (node (lf 29140078370853) (lf 6241755205) (lf 9372022478413690945710) (lf 737287)) (node (lf 12684992677) (lf 1558297154291458122) (lf 17249050849) (lf 11274977320))) (node (node (node (lf 1302673) (lf 139653412798566) (lf 1302673) (lf 1302673)) (lf 35738222026781) (lf 127558718357668) (lf 3473749)) (node (lf 12684861589) (lf 4765294659) (lf 68726792478821) (lf 1089553)) (node (lf 8412526040113556504708) (lf 7449747535) (lf 1153052362061512880) (lf 10200743953)) (node (lf 16040452263) (lf 68725987057741) (lf 3449251) (lf 126455917625396)))) (node (node (node (node (lf 10872733828) (lf 125357211287616) (lf 10872733828) (lf 10872733828)) (lf 1482805) (lf 140202833862863) (lf 3195163)) (node (lf 1220629) (lf 139100906021037) (lf 66527500754985) (lf 3506535)) (node (lf 53328528793625) (lf 15503794375) (lf 139104127590605) (lf 15301640197)) (node (lf 1044928033423917192) (lf 12396644407632502292496) (lf 140754468831452) (lf 15435874321))) (node (node (node (lf 1237127) (lf 15033172052) (lf 1237127) (lf 1237127)) (lf 991285) (lf 123709622460577) (lf 3424567)) (node (lf 1253401) (lf 69823350956063) (lf 16712016101) (lf 3539315)) (node (lf 1335331) (lf 1663051) (lf 17114718439) (lf 11274616839)) (node (lf 4094009387) (lf 14967054535) (lf 140203706269886) (lf 10201284632))) (node (node (node (lf 1679505) (lf 128657893703776) (lf 1679505) (lf 1679505)) (lf 1531963) (lf 57731139264581) (lf 3162443)) (node (lf 6241361947) (lf 1581121) (lf 61030076801099) (lf 3539325)) (node (lf 88253503491431971867082756) (lf 13758980293) (lf 16040927441) (lf 15301640199)) (node (lf 4228243499) (lf 1810525) (lf 17249018049) (lf 126455112319016))) (node (node (node (lf 1433735) (lf 138555109113976) (lf 1433735) (lf 1433735)) (lf 68723570860085) (lf 13208364209916567371846) (lf 3440987)) (node (lf 1302559) (lf 46734143692867) (lf 68726792478765) (lf 11274616837)) (node (lf 6912548903) (lf 6375989319) (lf 2039929) (lf 12080021521)) (node (lf 106114751783081) (lf 139103322218701) (lf 3227913) (lf 139650057355316)))) (node (node (node (node (lf 303109) (lf 138551351017536) (lf 303109) (lf 303109)) (lf 11363464594523139899412) (lf 1144037465621381278) (lf 3211553)) (node (lf 46731190542357) (lf 139101174472885) (lf 57731139051561) (lf 3457387)) (node (lf 53330676293657) (lf 57729796874311) (lf 69826438324327) (lf 15704342533)) (node (lf 58827026571307) (lf 123709085556937) (lf 1153060608667254972) (lf 16643981329))) (node (node (node (lf 79790579942186610048679940) (lf 16643981396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 335897) (lf 9445746397716005126304) (lf 3440955)) (node (lf 972865490711117960) (lf 8523341871) (lf 136904835899561) (lf 3424633)) (node (lf 6644129827) (lf 12175256455500821782594) (lf 17114718383) (lf 12482723847)) (node (lf 7315365933) (lf 15101272217) (lf 17249067257) (lf 128653061865496))) (node (node (node (lf 1679533) (lf 126459138850916) (lf 1679533) (lf 1679533)) (lf 11584834533905444192282) (lf 59930430971973) (lf 3178833)) (node (lf 6241624093) (lf 106115691421857) (lf 131407546245323) (lf 3441023)) (node (lf 99517413499043) (lf 14832771277) (lf 15906709713) (lf 15704342535)) (node (lf 11879702699) (lf 53332555816989) (lf 3162371) (lf 139649252048936))) (node (node (lf 1695919) (lf 68723839311917) (lf 131407143297191) (lf 3408225)) (node (lf 6375612447) (lf 55531042054213) (lf 15906726117) (lf 12482723845)) (node (lf 127004935774371) (lf 16040730831) (lf 17181909224) (lf 12885426193)) (node (lf 11879686313) (lf 138553499295900) (lf 3260685) (lf 12482986042)))) (node (node (node (node (lf 1351813) (lf 123158724870216) (lf 1351813) (lf 1351813)) (lf 103366241058964) (lf 12986944728738600452128) (lf 3162411)) (node (lf 83418980732527781374738436) (lf 139100905971869) (lf 128108608659657) (lf 3285391)) (node (lf 123708011454623) (lf 119310502125765) (lf 69826438324271) (lf 16912449541)) (node (lf 10994520702001000833058) (lf 8265082710607389065360) (lf 210015244501054) (lf 17046683665))) (node (node (node (lf 7379454313395251101828) (lf 15301640282) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4362510361) (lf 7181475939) (lf 3309885)) (node (lf 50031738707987) (lf 140200686117051) (lf 15638012073) (lf 3187075)) (node (lf 11476983971) (lf 5436448843) (lf 140203773485263) (lf 13422362631)) (node (lf 12684992683) (lf 136904298930377) (lf 17249067201) (lf 98967321215016))) (node (node (node (lf 647185) (lf 139653278580836) (lf 647185) (lf 647185)) (lf 103366643761306) (lf 13134568224772871192612) (lf 3342673)) (node (lf 14832345243) (lf 1153027620231151776) (lf 1071986469458493610) (lf 57349)) (node (lf 125906229469349) (lf 15906611405) (lf 1153052362330144976) (lf 16912449543)) (node (lf 11745452199) (lf 68725718605853) (lf 3227907) (lf 12080283700))) (node (node (lf 663569) (lf 95507501207548606221221916) (lf 127558852591782) (lf 3375461)) (node (lf 12819112095) (lf 112163609419908) (lf 139104127639781) (lf 13422362629)) (node (lf 1035920284480454790) (lf 14966972615) (lf 2072701) (lf 688145)) (node (lf 434227) (lf 53332690034719) (lf 3211535) (lf 128655343566906))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885590080) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417811) (lf 15101321423) (lf 3227925)) (node (lf 1812111379) (lf 103916399665325) (lf 57731273498697) (lf 3408231)) (node (lf 14966841503) (lf 12027628456416746422278) (lf 15906676909) (lf 1089626)) (node (lf 792726454291169416) (lf 53331750412361) (lf 1711436585126035516) (lf 15033573472))) (node (node (node (lf 319495) (lf 138551887888456) (lf 319495) (lf 319495)) (lf 532533) (lf 123710025113761) (lf 3391797)) (node (lf 1237015) (lf 69823350956091) (lf 136904835915977) (lf 3424627)) (node (lf 7084274890716363292816) (lf 8560262138234951729288) (lf 17114718443) (lf 1187975)) (node (lf 837765199746654370) (lf 1531274456545656852) (lf 140754603065534) (lf 105563317338136))) (node (node (node (lf 9887797121271134814212) (lf 17046683738) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8120705065) (lf 7181459523) (lf 3211591)) (node (lf 2214830107) (lf 864796144299262110) (lf 61030211084331) (lf 3441021)) (node (lf 55528357437477) (lf 7315497029) (lf 16040960233) (lf 1106010)) (node (lf 15906218149) (lf 1558297154291458074) (lf 17249050817) (lf 11275026472))) (node (node (node (lf 1433745) (lf 136355146301546) (lf 1433745) (lf 1433745)) (lf 68723839311931) (lf 129757741613220) (lf 3490133)) (node (lf 14832345237) (lf 5033730115) (lf 59930565189709) (lf 1187973)) (node (lf 1368103) (lf 5302214727) (lf 1153051262549885104) (lf 10201735192)) (node (lf 16040583343) (lf 68725987057693) (lf 3482023) (lf 128654940913716)))) (node (node (node (node (lf 1089541) (lf 126456722931776) (lf 1089541) (lf 1089541)) (lf 3557187605) (lf 140202833862815) (lf 3244315)) (node (lf 29138736029715) (lf 139100906021021) (lf 57731273269289) (lf 3539303)) (node (lf 53330676293663) (lf 15503843527) (lf 139104127590573) (lf 15301910628)) (node (lf 1044931881915957384) (lf 14027448525) (lf 140754468831420) (lf 15436226662))) (node (node (node (lf 1368199) (lf 15301640276) (lf 1368199) (lf 1368199)) (lf 532521) (lf 9445746397716005191888) (lf 3522871)) (node (lf 972865490711134356) (lf 8523341883) (lf 15638241481) (lf 3252619)) (node (lf 2617548835) (lf 58829979623499) (lf 16040911055) (lf 11275395112)) (node (lf 7315234859) (lf 122060287819926) (lf 17249067261) (lf 123155503644696))) (node (node (node (lf 1679493) (lf 136354475212896) (lf 1679493) (lf 1679493)) (lf 11584834534455804051498) (lf 59930162520133) (lf 3195211)) (node (lf 4093911069) (lf 35738356260897) (lf 61030076801067) (lf 3359103)) (node (lf 88255274378863047984037892) (lf 14832738507) (lf 17248936145) (lf 15301927012)) (node (lf 7449468971) (lf 53332555817045) (lf 141303956119745) (lf 128654135607336))) (node (node (node (lf 1695879) (lf 139654620758136) (lf 1695879) (lf 1695879)) (lf 68723570860077) (lf 13208364209916567371814) (lf 3490139)) (node (lf 2214846491) (lf 55531042021443) (lf 68726792429645) (lf 11275378728)) (node (lf 6912532515) (lf 14027448523) (lf 25233924200) (lf 12080783412)) (node (lf 11879702697) (lf 139103322218653) (lf 3178765) (lf 105565599039546)))) (node (node (node (node (lf 565253) (lf 139650862661696) (lf 565253) (lf 565253)) (lf 12617949348) (lf 1843297) (lf 3277089)) (node (lf 46732801155093) (lf 139101174472877) (lf 66527500509225) (lf 3178861)) (node (lf 87045020344130017658339344) (lf 12101532526851584983048) (lf 61030076833871) (lf 15704563818)) (node (lf 58827831877675) (lf 14027432137) (lf 2089087) (lf 16644186232))) (node (node (node (lf 110512261243017) (lf 16912449620) (lf 110512261243017) (lf 110512261243017)) (lf 991273) (lf 9445746397715736690848) (lf 3522875)) (node (lf 1269787) (lf 8523341855) (lf 128108474212521) (lf 3449251)) (node (lf 87650737709102135901454371) (lf 12175328513094859710530) (lf 140203773485287) (lf 12483354682)) (node (lf 90673421238059478307651620) (lf 16711885001) (lf 141304358969569) (lf 136349643374616))) (node (node (node (lf 918828892453732484) (lf 128658162139236) (lf 918828892453732484) (lf 918828892453732484)) (lf 105016045559979) (lf 13134568226422340206660) (lf 3211601)) (node (lf 10805813403) (lf 141300197728433) (lf 130307900137643) (lf 3473791)) (node (lf 125906229436579) (lf 15906513101) (lf 15906709681) (lf 15704580202)) (node (lf 11879702695) (lf 51133398294605) (lf 3187075) (lf 102266661453876))) (node (node (lf 927837191354318982) (lf 68723839311901) (lf 130857454854342) (lf 3440993)) (node (lf 4228112411) (lf 55531042086981) (lf 16980484331) (lf 12483338298)) (node (lf 127005338443943) (lf 13893198023) (lf 17181909208) (lf 12886089792)) (node (lf 12953460909) (lf 138553297830044) (lf 3293453) (lf 123157785346106)))) (node (node (node (node (lf 1613957) (lf 125357748158536) (lf 1613957) (lf 1613957)) (lf 103366241058964) (lf 1585320401457250336) (lf 3195179)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 128108608659625) (lf 3309935)) (node (lf 106113677893785) (lf 128107132035271) (lf 69826438291535) (lf 16912523388)) (node (lf 10994736874783114616866) (lf 186923151433796) (lf 1720444884026638398) (lf 17046839422))) (node (node (node (lf 237585) (lf 15435874394) (lf 237585) (lf 237585)) (lf 3557105689) (lf 6778806339) (lf 3350935)) (node (lf 10404224882845128286226) (lf 140200686117039) (lf 136904835670185) (lf 3219847)) (node (lf 93469629776035) (lf 7315497035) (lf 140203773485231) (lf 13422878792)) (node (lf 11879686309) (lf 123709622395033) (lf 141304358772929) (lf 102265856147496))) (node (node (node (lf 385055) (lf 128658296356966) (lf 385055) (lf 385055)) (lf 104466155389082) (lf 13134568226422339960868) (lf 3375445)) (node (lf 10805813397) (lf 9445602264933595480224) (lf 129758144315562) (lf 1105925)) (node (lf 125906229502117) (lf 5436465227) (lf 1153052362330144944) (lf 16912539772)) (node (lf 12819226795) (lf 53332555767885) (lf 3326211) (lf 12080332852))) (node (node (lf 1187977) (lf 106115557187765) (lf 1071984270166769830) (lf 3391845)) (node (lf 14966595743) (lf 125358017388676) (lf 139104127639757) (lf 13422862408)) (node (lf 1035923583082487942) (lf 16040714439) (lf 68726792364093) (lf 1187924)) (node (lf 3959857203) (lf 69825498701903) (lf 3244303) (lf 136351925076026))))) (node (node (node (node (node (lf 1335429) (lf 12885639232) (lf 1335429) (lf 1335429)) (lf 3959840803) (lf 17114603743) (lf 3277077)) (node (lf 3422724115) (lf 103916399665309) (lf 57731273498665) (lf 3424615)) (node (lf 8191210140627843104918) (lf 13893181639) (lf 16980484301) (lf 15033171973)) (node (lf 1044931881915957412) (lf 53331750395977) (lf 1711436585126035516) (lf 15301640209))) (node (node (node (lf 581639) (lf 139651399532616) (lf 581639) (lf 581639)) (lf 434217) (lf 141302345490593) (lf 3359031)) (node (lf 10671562903) (lf 8523358271) (lf 136904835915945) (lf 3473779)) (node (lf 8264866511433774596240) (lf 8560262142083443769480) (lf 16040943823) (lf 10200743943)) (node (lf 1053937981860438178) (lf 1827033) (lf 140754602934462) (lf 109961363914776))) (node (node (node (lf 1286289) (lf 125359358771296) (lf 1286289) (lf 1286289)) (lf 8120705049) (lf 7181459491) (lf 3457353)) (node (lf 1946378261) (lf 1144019871287591070) (lf 59930565173323) (lf 3473789)) (node (lf 55528894308389) (lf 7315628109) (lf 17248936173) (lf 15033171975)) (node (lf 15906349229) (lf 1558296054712582170) (lf 141304224555201) (lf 123156577386536))) (node (node (node (lf 1695889) (lf 138554169589866) (lf 1695889) (lf 1695889)) (lf 33539064504365) (lf 1062977070777794724) (lf 3359067)) (node (lf 14832607389) (lf 6644392003) (lf 59930565189677) (lf 10200743941)) (node (lf 2751782947) (lf 6375989323) (lf 811059) (lf 11274616849)) (node (lf 8781505959783715651750) (lf 68725718556749) (lf 3514795) (lf 136351522422836)))) (node (node (node (node (lf 73733) (lf 128655746220096) (lf 73733) (lf 73733)) (lf 33538661834773) (lf 17114587343) (lf 3277083)) (node (lf 46730922074131) (lf 106115557138605) (lf 66527500738633) (lf 3391851)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 9298226494919463764140) (lf 15435874309)) (node (lf 1044931881915941000) (lf 14027448521) (lf 140754468700348) (lf 15704342545))) (node (node (node (lf 1630343) (lf 15435874388) (lf 1630343) (lf 1630343)) (lf 532505) (lf 8302034753247350751392) (lf 3359035)) (node (lf 972861642219094152) (lf 69823216705583) (lf 15638241449) (lf 3375481)) (node (lf 3422855203) (lf 58829979639883) (lf 16040911023) (lf 12080021511)) (node (lf 4094009381) (lf 15101272265) (lf 141304359002337) (lf 125354526933016))) (node (node (node (lf 1417373) (lf 138553498501216) (lf 1417373) (lf 1417373)) (lf 11584834534455804051482) (lf 59930162520101) (lf 3244363)) (node (lf 4093878293) (lf 4362575905) (lf 13355938164705535475786) (lf 3383707)) (node (lf 99517145063587) (lf 15906480331) (lf 17248936113) (lf 15435874311)) (node (lf 4228243495) (lf 53332555817037) (lf 17248821441) (lf 136350717116456))) (node (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 68723570860061) (lf 13208337187768711561254) (lf 3318163)) (node (lf 2214846487) (lf 46734412161093) (lf 68726792429613) (lf 12080021509)) (node (lf 6912598055) (lf 14027448519) (lf 141303956185305) (lf 12482723857)) (node (lf 12953460911) (lf 138553499295948) (lf 3195149) (lf 109963645616186)))) (node (node (node (node (lf 1122437) (lf 13422461000) (lf 1122437) (lf 1122437)) (lf 12617949332) (lf 1585320401457348688) (lf 3457315)) (node (lf 46732801187861) (lf 139101174472861) (lf 15638257893) (lf 3195245)) (node (lf 123705863954589) (lf 12101532530700077006856) (lf 61030076833839) (lf 16643981317)) (node (lf 58827831894059) (lf 15101206733) (lf 210015244632158) (lf 16912449553))) (node (node (node (lf 6198790635083801870468) (lf 17046683732) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 991257) (lf 9445746396616225063072) (lf 3178813)) (node (lf 50031738724379) (lf 106115691405487) (lf 16712016073) (lf 3473785)) (node (lf 11208532131) (lf 13826097355) (lf 131407411994831) (lf 12885426183)) (node (lf 11879686315) (lf 14564270233) (lf 141304358969537) (lf 138548666662936))) (node (node (node (lf 253969) (lf 136354743648356) (lf 253969) (lf 253969)) (lf 104466222637226) (lf 13134568226422340206628) (lf 3244369)) (node (lf 10537361557) (lf 869299194305052832) (lf 130857723322570) (lf 3506559)) (node (lf 99517413531813) (lf 14832738501) (lf 17248919761) (lf 16643981319)) (node (lf 12819243183) (lf 68725718605909) (lf 3195139) (lf 105565196386356))) (node (node (lf 139273) (lf 68723570810925) (lf 130857454854310) (lf 3490145)) (node (lf 6375596059) (lf 97926681079912863791333380) (lf 15906726093) (lf 12885426181)) (node (lf 127005338427555) (lf 14966972619) (lf 16712007896) (lf 13422362641)) (node (lf 12953460905) (lf 1826911) (lf 3326221) (lf 125356808634426)))) (node (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (lf 516135) (lf 1585320401323032608) (lf 3244331)) (node (lf 85772108734596) (lf 9298010295745849426076) (lf 16712016103) (lf 3482023)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 69826438291503) (lf 17046683653)) (node (lf 129204361715875) (lf 186923151433748) (lf 1720444884026638398) (lf 92369177608216))) (node (node (node (lf 368657) (lf 15704342618) (lf 368657) (lf 368657)) (lf 8120606761) (lf 6778806307) (lf 3547567)) (node (lf 10404368998033204142098) (lf 140200686117023) (lf 1925227) (lf 3375485)) (node (lf 1351717) (lf 5436448837) (lf 140203773452495) (lf 688135)) (node (lf 12685025453) (lf 136904298930329) (lf 17249050873) (lf 105564391079976))) (node (node (node (lf 647199) (lf 136354877866086) (lf 647199) (lf 647199)) (lf 1548349) (lf 129757943210180) (lf 3391829)) (node (lf 12684894365) (lf 1153027620231053472) (lf 130857655943338) (lf 1089543)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 1071986469257216176) (lf 17046683655)) (node (lf 16040452267) (lf 68725987057749) (lf 3350935) (lf 123157382692916))) (node (node (lf 1319057) (lf 106115557187757) (lf 130857387475110) (lf 3424613)) (node (lf 12819095707) (lf 1630279) (lf 139104127639725) (lf 688133)) (node (lf 1035923583015338118) (lf 16040845519) (lf 208915598770268) (lf 737297)) (node (lf 3557187619) (lf 69825498701855) (lf 3260687) (lf 138550948364346))))))
set_option maxRecDepth 524288 in
private def p2457864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f62fe8060939b21ec2b649cb892e117a4e4c2370ec9271e023804b07e1271628085e09323020c04084811321270e2888560922b245420c46778cf219da4e0c2250ed926fe3ca85bb12f926f63ba89bb84621e524dcc26b0b0526de244856c936b12ec3b449b38f2214942b049b19276160a4d7c57f135b24ec2cb49ab822609c44d4c4190b0623d433949a7828e22b2210c04b008e10841f849a5828e11624d1c76513430ee42ba499f82b6063a4cec08300fa0c2c25283b5064d1a861da85768847044c20c44218842108c35085750f29266e0b5856911cb11b447286a28c571ad431549998da6265e35a8686932b1b5c2f3839c8d431a844c9c22b0ed91a8621186a1010201fc11888b90ee91a86025804707e917a62f486a10ad126462b185650a5614043c684830f11263e12f8582931b0a2416249898106020429284f50ac125ee288855e8d9b1abc2f486cd1271197e15288e28bc316b42c6456f8b5a162a123c2470ee901264bd8795009204fc4c48769045a1dd2024c97b0f2a012424088c0809325ec3ca88c1027e25ec3ca89890ed2051c3b68449010201fc02580490ade0b84149850f093e25ec3ca856f0ed2197c2f086850f2210ec04180810f1a1584288898b82d611b24c4c08100fa12e40c7487990f219fa4bdc65f0bc21ac44bd4987890615b24c2c51308d925ee09f808100fa08d43b4856d12ef12040c742f185e21152341c3df0afd19f627185808cbf1a0c3b4865f046a1e5232fc6830ed219f432f8791087625dc1da87790efa124c22a84e109c61e644bd83cb0739260e24f89818b7e15ca4bdc5bf0b1525e6100856892ef0ed44bc45d78d7a175a445c88b00c11a0e09f86830f1a020403e84a3031d1a0e09f879112f625dc360843b010201f40c2818f02ca15bc3ca856d0d5e17a4341846d0a261e742d685b90f321e14271857f12ff0f443c049778f22020c040897b12ee138427185650f3212e43ca858d04561db4149897d84621dd24bdc483090a1e541da877892ef19f409f8791087611544bb89798ef20bcc3be4977810201f425d818e9177020c04085ad117517b62f6804490f721ec3594975812a0e7a2eac48f05e611522e9c5d50ba525ce13885828d3b0bcc300c4550d020e72290c0610a421804337869c833306540cc83c5078602dc05d8331065a2222325c6bb0c9525c61a582fc92df10e421d885f0a4621924b6c5830d7e17a4366888492470e5c49148d9852e23624b5c35506a2117a4b4c52f02ee11da4b2c96512cf0fac285858a92cb240c2c5858d07da23624b1c89b066d2516186894492c314bc2b1495f80fe020c3c283b108692576024804b0106143c2b2495b92b6207c24987ca92b7121424387c092b30ef421a49578526085a451c52f11452556250847692a723bc37f490d81c20d6c486495183ee0b624a7c6b10ad925360b8818a929704dc10a49498da6251e2f1856c8c8f1a7c32349458a5a11d24a1c71309c61c2a4a0c8d30d6124fe0e18054927b15fc49dc8cf0d7d2276292889c92730a9c2cd48c78e1e231c385493782b612bc23049358a120a642c6493382b612bc279846086c70d841b1460384fa08522efc0610bbe180a498c26b049d24be32f86c30ce524b60fd86ee925714742cb459185121642494c50300a9249e149858e91ab235445748c7802a004c46349258a0e1592491c5030ac92486283890c923f21e4330491d887211aa48dc43908dd2466207853f0b45245e1858474922b233c33848db8b4a236c2d3491383c201d21b1c3630b2d18963618624922312e42b9490f8d8619f2486c50900a9230e4618598921712dc2b849098a2611c22f1c5e30d65182635d8608920f101c2d3460b8d7a182a482c2650b05240e2868054920316dc47fc4a70ae523f629585a491f707dc16f48f98b0623de35888f58d861b02479c5e10d82160a478c3b10b9a15c218ec3b10b6a101c21a83ad06de15c418e830e91df005400883a091db127c2b848eb876a15c2474c4b91181221e15d888691cf12e42bb48e58bc21a12471c3f90b352386144858c91bf07dc17048dd8bf6147c03048db882214cc03a48d9852a01522f3c5e70cc9235e2e0857491ab0e84340c6810d3e198a469c6c30cbd23461d888b6919f1b3c366418783ee061a459c8b30d5d23361e88582919707dc0c648c9860611aa463c43908b118be2f4862e8c93179c32448c589f61632461c6b50da523062e58572917f0c2c23d48bd888215a245dc52b0ac522e614982e0916f17242b848b585261632459c6cf0d0522c61ab8054915f0bcc22c48ad8872115a44dc34d113522ae231846106b2141402a48a988c611841ac82fa913f0df444f48a78346137a452c173094e11ea451c52d00e9228629184de913f079403a489d8b66168a44dc34f0b15226616182c100e9225e29885ad0b45225633e86c30d611a2634f868890ff21fc002489381160e7a448c2c3082216aa2f2c5e50d01223e179839c911b136426f81c7069e0152445c5fb0bb301142ec85ee8ba7174c0024889800a01142e986bb0bd9189e367862689ff17e435d865289fb13fc27e8054910f09f412c4885855a1662441c2710b012206179881a90ff01842eb86bd0bf521f62fd806090f715fc43cc5e30d8921de0b9847a90eb056c2314873842a21c611582310fad) (ReplayFast.packedGroup 6 0x110c40b88c311fe20ba494c443102e19bc494882d0b96289c4194929891e24a2461c66f09121214419882d0b962392349c69f0d25110e337848111861d04380830b088528761598598943300d405948c38cde12043be8701105e286450e828104fe015425e8833090607dc1ca88c3105928764a88a198b9620cc337882f090628a2347c6c30d1d035606a82da8bf71444240882f0a26120c2ae883109e620b22f7ca1d0a3201842fd86bd0bde289450c4a2b891e28a64168a27931a287a512c4eb09d20112511c2f908cd23ae47586b094430e5c219490d8b1a24342c746c189ee13e402a466f91d220cc33781f705b209f450f45f98bf20182337c8e91066173c2e288350ada1ac436186c10cde287e11587da943b0f9450dc2790b0528662c0857f04f209dc1f18044856b0ad450bc3ff0b3519be3a0870104fa2634416866f09c620c412b81a3001519be4158a150afd17d6022866f0be928561e88828885710ac2b24a0f8aba0d542b14a05887220b22ebc5d7000928060d082568c83195435e864093ff0a0c2c649f78276095a4fac3d10afd23ae36186c10b01110e43b800a82db05b4221846c897b12f447549e78a26165a27fc38909fe01824f0c3f913c1270611487a8931b056c3014979846e1ea2494c5cb10652396259857291b7173c1cc8562918722a42b248b985f2117a446c25d04ae036444648a98a0a24a244cc201055a093a370c6c50cea0f944f385828d0f230c343469d87d60fb402a458980a2014c14e454584320854071809e8a131fec132880e875722a400e8462863b0d541cd42d188721a72026c5b311720b44026806900d61b843988911063a26342c785e10a12248407285010dc200240b0821a863b013416887310b66244439685a513fa15142f08293045a1ce2026ca0f117216cc46d8a0f0b66281c45c804d0a66075c2d18407140a12e445c8a0f11320c7447287bc863b16cc45c8a07141e0eac026853303ae0af42d18407140a0c744e08561040223942c449638d4615a22c4c4f509c21622472c04d057a16cc11682330aea0ee43d2431d8956202c11687c8809b22e450783ab0b66281c03a8411057e040c18783ad0772013448889fd0956258a0d4c15108c101362d98911141e22e403a84110756040c2d98a07061e0eb41dc80fb063a0afc44c804d100a1ea412187c2809b22e42d98a070756283c03a84110b4622744fb89f512b605f44f8851113fa15142f080e707e20134029800b035204f409f868105e6207c3f787c102d623944bc49fd8b6615ca4fbc5b313ed27d62d983cb13ed258e40587af04861f222c4c95b13f90b461d585b305a227d42c4874d11db12ac2b94589941e22e42d988db07560b444fa8a0f0b66281c45c8899140216241dc858f0bc20f2c280885310aa1fdc41687af088207f423ec0950cca0e7a1d5ca0f117216cc29589e311da127c2d28411075611f4489c02d12250b4650785b309ea14942f085a505a209544b184da93eb27c450785b3140e22e44ff84e10b1617841e58589142207ec4fa873d0e82284e1798a0b873a199633285690cf21aa24ffca0f0b66281c45c89ff1416284629982c10b49282e0fd8a0b13e927fe2d9891113fd283e2078896941727c43a8873d0e8227ee24289fa93ff28042d98a070b12178427a84e113fe14ac4f1849f075611d2504c02d03c205e24ffc1fb12b627fa500c5b3140e16242f0850109ea13842c783cb117223b42b88481097215142d185a5081e104450080750ea21cf439687550e9a1d040a384411419280615e81fb13fe1fdc0fe8a00940f0ed44854589940e039c50185b311720b4429885330a5616240298295141201d420885a701f6040c18e83f094131ce411c872c8b13281c2c480e70796280c16885330a621494295820b11720a74504841100ea002437087510e7a1cb43aa815f11b2123422083570e82282c3a68147141b0bcc3404a0b8956119a504c5b3117214c429985a7057e01d4113872c940f16cc16889f793ee15ba501c5b312210b4645c85b30b461694203840f08220b445018571076a0b140eb8a058aba158c283839a940716cc45c85a50b46103c20882d1080e120424f84ab096e12e44e082c503ae158427084f503f628064ff8225101527fe11389fd93e21f043e189fb85e627e62b484550bca1a9a4e0c55307360d4c2c542d1857a0a5414b82d100ea1b8449080550b160d4c2b048b98b66020404184290ade27044fc85a50ac612e43b488b9044e1db245cc06500c622e416249f98b6627da4e0c5b30852163c141828913821dd24fbc5450ae527d603a889913e710442d349f1887210ec42e45f98d7617e2340c39d0d0211624f7c5b30ae127b6271857e8cc31ad4330467f8d6a19fa4e3c9c70da927ae114876493d3172c2ba49a58872121c4d249e7819a10624f2c4410a26262a316c63f0c5926d60b589b4938f1a2423544298842020c03f8047009610a41f889c707e9278e2d6852b0b4527864a4859693bf020c04085110a26158427a879093bb26642cb49bd8b9e17244de49db8106020427084e30abe148c3c849d982e611da4ebc56d12820e724e3c5c30869257e1228774885310844e384150852257c1d989c90f292636149898c93ab056c24e846293a70ba41ce49d1854a166245cc08100fe22e24e7c4ad0ac9)) (q (ReplayFast.packedGroup 6 0xba425581e8828708040a142678ca60e220a1c3f90e5e1bbc00d83cd0da61b4436b86610bee18fc33b839d087a10fc21d83c50786105c17a80bb06ba193a002c0050f8e050c519423f8a4611d20a1c00502861f1a0f4c50108bd077e27a858a828708f42ba83b90f59001600287d3028608fc436414382861f4a0dac23d0f71050e11e89a10f7100163cf823f028620d4421886b07f2006c1fc83cd0e361d6c0fe86d30da21b5c33085f70c7e19dc4ba83c3078a1edc05b80bb01720ee400289ff10b1050e0a1801b07f221041fc823d1475050e36b86770da218fc369866103fa092c38288330e2e1d5c3c98841079a0fe42fb8975078a0f0c05b80bb01720cac0028857028621944b284fb0b1a162c26e80e70376077c1f881a506ae04e4232414385ce1b4431f86d90332111c196832f098e175c2e985ed10fa099c0a181e9036900161738239087610fc2eb80050c26194408a841b06760d7419a4705946e20a4382883b13fe0ee411e87aa8e0b1e0438286d30cc208e44038a39087620fc39e83cb12ea28ee4d087aa9473051c369867f0aea0ed440c8493115d28de51b8575077208f42b984ab0f5d28de3698661047a15d41dc83b50f521e9c51ac3cd111d1e7e3e8879f14631c943e7479f8f8a0fe43e183cd0e561bac3b381fd14621f343cf865d0c6a233c2f483c50786166c2cb80bb01720b9c157851106d225942fe87c9087e176a3cfc57507720e7c04a879e94631cac375876703fa006c36986d10bee18c431f8a31088e06641e283c3016e02ec05c832d065e176c2f885fd04ce0abc1264a33847e21323c5c78b0e9e222a518c4450ccd28be1c18416879f0f3c1c34a2d844e1f3a1c3c387082d25ae4b5839a93ff12ac2b849858f7608d43f3496589f6135c2c5858d1136039c1f84963812a22361e6839e8ec3110428986670da2165a3aec36f07351d6615882af11151d5624f85728ea302ec444474d894a15c23a4c07b00f2107232cc60f0cb20e223a2c781001218f23a0c1fd0ccd1ca639480bc8e7b162c2c7829709f91ce600d87358cce1b42398c1150bba18521eec3dd0e5b0bd41ce464f866a176c32747298c1621f2392c23504561eea391c84d07a22102390c37106f60c9a38ec1a311191c5611b82350f3d1c4642883d110891c3642d84910fa51c2636084d68e0311044c246ed80361bb237ec86909c6216a37ac9f109c61152376c9390fd91b9621d845480370ab42cd40198036006410c403b80fa00ea371c22d045e1e7a36fc02f005a11fa36ec1390372057a367c14511591b0e2e3896480171c0400546bd8df21b7235dc71d0d9d1ad638486c28d5b1c6435e46ab8e421aea354c7150d691a9e37e86ac8d4b1bc4355469f8dd21aa234dc7110d4d1a5e38686a48cf31bb434f466d8dea1a6a31ec7050d2d01d6372867880531b8c3364017802e00a200fc6df003d0036006863c8077005c01d4037802e00da01cc017007100ce03b802100650026004807480171d0400546dd8e72002a367c75d00151b0e3a4800a8d7b1d6400546bb8ec2002a35ac75500151ab639e800a8d571cc400546a98e52002a353c75100151a963a6800a8d3f1cb4005469b8e6a002a34bc745001519e6392800a8cdb1c8c005406b80d6002a034c069001500be017800a805b00b400540298052002a00fc01f001518f636e800a80db01b4005402b8056002a022c63d0089001631e800480c31a6c03045dd8d36177232cc69b0cb1176e35685da8c331ab430c46058d5a18122f5c6ad0bd519a635e86968c9b1af4326461d8d7a187230dc6bb0c3517de35a85f68ccf1b0c4b1463f8d8619a2318c6c30c6118d63678666836b18fc0da46238c7e18d230bc6790cd904d634f81348ad31aac2b445ff8d5215a22fbc6a50ad117ce3538568836b188c0da41358c2e04d2030c5ff00c101162fb80448be317c402245dd8be60112002c5dd0009176e2ed800485a31214168490d80fe24324aec08112b924262208908934f121c4d349918b5a264208ac0790229026e008809a8297004c0a5414d80260532182c02706090bde00a82f68067003c019438b80f60e2a1c4c07b071102660088098931312c435049718b8227fa18ec0830639227e2d68988861f00bc187403b805200ea1cdc0830735028600c80a0813f006404f40a38032028a0fcc08103f1049603f8124806f00a401b4039805200e2093c07f024d0bee017889e815300ac054417d805a05f20bcc02d02f1007600e82fa825301fc094417b805a05ea0bfc02d02fd0bf600e82fc82c7006c0b14161803605820afc01b02bd230e00e8970914712cc2bb466f8b8a19ba2fdc0350161110e22187410efa0adc15c8075118617ec0fb88a30946158c514c36f08e922f6186847e8d471b0c35188bc8bf7230c2fd882b122220cc11582370fb61ea413e8a278246237a359c4f50b1919be141890d05c117ee41788c308860aec41b82a1144e20cc2fd85990da61ad4359866f145128ae08e82e08cdf261c41945fb906607dc22182bb106e17ec4a482a10cdd289e4618910944b0dfc1b88562925315741b985649187110c46184a30efa1d0415c82b7128a01d2461c5cb106628a422185cb106620bc15d88370542120c2e7882b0ada1acc35a86d30cdf166c1fc88288887110c40b866f118628ac41948c39252) (q (ReplayFast.packedGroup 6 0xb224efc9df13761dd4210878507be172c040807f05be0b84150825f15bb26c42cc49df887226ec3ba84210f0a020c040851113be1e642e585610ac6138424084b7155e1de256dc3470682107a519c3fd14652b6621c846c95af127c4ed49bb93762b56116876895a70a9c21c848702d61a1c236499d933a1de24efc5bf13bd26ee210878501060204032806300ce26ec28882310f2a12e42b1855f0b7e13843cc874515a30f4449e8aca959f063c0c6813702c52b2e1fc8938937726ec15385990dae19dc56584210f0a01940318067159b0fe43a24acb897210843c2877d122215dc2df83b90f321d941ef84229393020403e806500c6019c2b68481091e12543c48769031e056c560442193920ecc21043e984ea0bbe1f4858281470f9c177839c808f01fc03e8047014602ca564c3c30afe2b1e19584e109ad113622682f69553147c2cc49c993921e542e48aa8958b247c54049778ed215b40ad8976958709942c04ac184561db24dac32906420bfc4da846e8217042c20c4abf8b8a249a55ec4e308ad2aee17987789573181404c4ab7846e1e5255ac4ed0afd26f61ef887a884326f4210426984d20e22559c3d70afd2ac60898914955f0f7c55649b38106020427084e313652ab6179845515571794363857e95530ec42104aa783ee15724f0c1a309b913fe10c821501c613fa142c285050e0152394c219042a118423180e306b213fe0e3805487db0d6c0738054851b0fe42b686b10d5e1ae44f089d70c7e233c33b82f505e60f142cd86d9082e03d40e884fe85170a341f6869d12420a2c2c643c987920f0c07a80cb0e510a362c7858b051a2482552c4fd0536163a1c3c4a302ea11da178c4ed05e10e161c3841708320e14066888a95470afc2d34aa1857a169254fc5c5153b07dc2b24a9b894605e254cc3990b9e10da22ec01500261172458c0450d3213c234fc76500121a7a003c007116129860038a6094a3001c528450b800e142a49fc007127d1cf6003873c8e3b001c38e406b800e01aa384c0070e1101a600380688057001c015406d800e01b2016c007005900be003802e8dbf001c36f490d800e2432337c0070cdd22a600388a88d3b001c34e46c1800e1b022a2c0070a89248600389208d87001c36148d9800e2362455c00711550156003805489fb001c27e434b86960cda54bc1b9034901d603a85c5052616340038921042e03942c74a958b5e162a549c007005a00bc24084830d36148c23c4145828a0504444494192820e82548c4b90af129b629c8a6c951f14d42d241e9806207a41af83148a9315242194a8580622a12546c3db0b052a2e08d82de9513144c2cc4a878722156a542c301062903ce155888a81e303c4079859a87170814333435f86be0e2a1b0c41f06c20e22378c2eb11110406080825c800f001c3784a8387ae160a540c3d7073d17ae1ef8972806717ac0194a7f86d611aa53ec4a70aed29ee17685da8df316b42d34007800e089437c4a798b962682485c5cb121529de28c85f894e3125c23147198b8a1632352c3430afd184e1fc859b078a0a8405a8258803317144a84007800e00643528a710e3208a42e5861294eb16ec2d146398bba18e413d4a738bd21aba538c22b0de300643784a6f84fa095a158c2b1142d079e0ba81eb03cd29b60d084d893e70afc4f9444d91ea11342bf4a6b8a461c6a226c8d30cce11341ce4a698762299e2e68574825310f421f85d2815f02cc05780f9025124be497841894cb17a435f4a6389de09cc2c34a6185320a6c02a48b18b1a162c14c829b116124fe2c6858b08c2039c49f4a5f87320c9a151c8150546200252ec15b08c103f607e812494b71e1400486b494b309dc277858094af10fc0ff866694ab16dc4d04a538b7a241a528c00900552616200892a9207148c23b407780f601dc18b8776829b0e5c21b4131826205323ddc6bf0c6a0f0a365c6230d95196e1f6858e8a17142c48144218cb601fc0418421086d196e03f8083086909a6022865a812f07f413480968f0302541d04005800a0cec3dd89850b961e02527c49f0aed29361f2826f0b05261619d8984946309b42c045eb8bd617c24ffc11101a210624e3c13313fd0cee1138a31000a172c19d43038a3a0c0c4e3892a949702bc05880dd025129261dc8576854b0a942cd4a4789e6117a30ac4650dba13721e9c3d30c292916432843b10ad185605b83c480c304540308614922f0cac26b449b8936245a518c227146129061368581035a0932157c2b1055e21f2002c00514811b3e27786ce9487166c15782b10b0615fc20b86d904da0d044454a418f7608cc39287a113421f9a4b2c34907351db63b680090d4900164b28005044e290250ac3df142929063e387c5147b0ab451e4a3f81c202ca51ec3d107f226e449d859a9477002433c46ad80121ab251cc6c90cee10621c3c3e3070d1cc62ec873110f928de289885e94670e1420e473187fa1b641b183e30e6210724ffc4c90339259611387d2812f025c109479f81220e7a36cc3fd0db11e0611687d68e9b0bcc18a471b8942245a382c23d0f6d1ba609d81a48db30d8c20b4651876a1d32327c2f30749184e4d086e8867708943df41e980620c5a0a1c49708c1001600287eb0fd226143ed87df0fba0f340a187e103d21f7c3ee83f9003507a63698661073a) (ReplayFast.packedGroup 6 0x166a575c3df108d220e441857f100a0f7c4044ae986a20072573c4ed0366222a572c86107ae20f2571c05100a60a7a497c5cf125d1b0e0ad821c8cb7171c32d86c295c30024355414d8b9e053256fc1f70946063245dc14f11752b5e137858492b30e644ac4ad5895e13fa104c2090bd12b3624e8abf82a20eaa019c111022600ca3a8c0b70ea12af60f5818483af075c2b04abb8ac6156c0e081f8956f18642f845a98a5616ec2d4435f862a0d7c18b4aaf806e0c9a556c8f513e92a9618383ac952f07b42af4a778a3629da530c4a3153d29461eb83c6851f0a441478054947716bc4834a15846e08c43d240fd886e03f421649dd8a26277438049ff8b1e162c28389c8833f067c00449eb8a82169213fc28104fe01524edc32d11150a2e2e1828a93a327443e4848b10a5274624184910f950fb642683cd1081011e02383ec8517011c1454729808e1ca2003c047000d27260238a608a17011c285493f808e24fa39ec0470e791c76023871c8e13011c3844009808e0022337c0470cdd22a602388a88d3b011c34e46c1808e1b02490c04712411b0e02386c291b3011c46c48ab808e22aa01bc047006d00e6023803885f7011c17d4055808e01524e3c1b30c7126fe21c848308a926ee21d8abc8387070c0b146ad808e1ab227fc04702b62974231835909fd26d60238407120e168c16182fb01520eb24d9c5c9140d0a160238284935b027410b49a3882e27fc134499f87be27b227ec04709fa13622a4c5470a91264e0238a3a9323266456c497f808e0024336497d808e2a942c549778b962a421bac375066d22fe25488be851b120c1e6828c885f10c42ab842e92cb06cc458495f8a261f923b4c4bb0ed125762e78aa6925f048c21a461b8c3617b2493c4bb0ac90db61b6896492271b444424223855a080411141b7836e07e2212c047084a048436085608113022405e490189c20b42475c9d112762b0a45dc1730315227e156879d8cce1b442cf4799935a27b2152c93b05491e562898ad28a43233c31a859b0b2e0f0c0e883690a411e2e10087848f1308043ea478594ca15fa3bec10305891de60238a508eeb285441583d710711aee089892f12e914ee207853b0b4514f629e85a4864b011c00486ba85fb0c94193835105f91dc601a818e8ed300d40c6476583c6012602380488deb12143b24429890a10a219dc20b0675126e24c849a87e712fc37a43ef87de01441f9476588722ab20a2c01302890cee2ca833a80c301e4030449b89360eaa374c70f0f151b3e24386ce870f14bc1c346df8a6a11fa35ec1ad138d16c60ed86e8810304e454b407d808e002434d4067808e002435e4065808e002436f4063808e244a024c0090059011e033806500c601f43b689eb00921e24023877901021e54258c4b1078215da2c3c2830b1d0206033806500c62b0403ec5870f2a16c4023877900921e24040807d02b612d40c7458780921e2402389890ef1012e04583a4808f011c188804b003909161fc83d1082d011e12280490f12011c22f424580921e2425584af0ee1011e024878909c214043cc824500921e240238795084312ac46040478eca011a122c4210f0a1dd4023877d07be01243c482450b0e097c10a815b15a909163ba80490f12020403e86c50bc61da43ca824512ed1da63ba879d15a9011e023806700ca018c4dd876c8ecb1df4210878507be01243c4808100fa15fc36285e30ada08d4240899f0ed1011e023806700ca018c3b682270ed1011e032806300ce1e743b682290eca1e741dc80468f3b01243c484b3010201f44cf479187fa24aa3c6c26b0b011dc63ca85b1846a1da2123c49708ed01263b8879d009216cc123442988722aba123c049048e268a0b0c13902c101fe0d184d880931dc43ce89bf0f2a1dc43ce80490902264449340498f2a020403f80490f3226cc4be82e10107097c475856c80931e54024878d0ee21e7445d84a30ed210a44c985b112bd01263b8879d113e1e4421d8429010601f42b686b10d6e243c34489010ef2162c270845508ae0ba402489b492031dc43ce889f0ada1ac44878791087610a42c584e10baa1df2123c90112ba1e644d982470bca1b1c4bf857e93671dc44d9879c9203091c2f286b712021e343b8879d130e16cc3ca497f884225fc3c249bd85761692123c24712bb2adc3b8804d0f39091e3be89010f1a10e43b8879d0f32091c2d989b3124e120425b8abb08a9249e3b8879d0892020c04085630a4a2572123c77d0ee21e743ca8927048e26ca493c4210f0a24043c689bd130d16c62d88926848f16ec123499d84e61602480c7710f3a08bc11982370eea1da4480879492ab14ac4aa41cf8a3e16640e78ad88ee3019c03280630ee21db44ce89bb84561e523b8c77d157e1e644ce879508421e141ef87710da61b442f188f50ada261c2bf848113b61e323b8c9bb0eea020403f877104fa0b5c210878500ca018c03382a1159a166a3b8cabf0f3210843c2899d0f2a1dc41ef89bb0eea1654040807f00ca018c44282c90a220b5c12f85830d8a178c4e489870ef21c6c3c64abf93761dd42148abe933b26743be49df8b96281a4cec4210f0a277c3c68adf0f322b5c1ef857f0d8a1984447899c95bf277c3c689bb0eea17043aa49df80ca018c4dd877513be1e642e08595010201fc16f82e10506)))) (q (q (ReplayFast.packedGroup 6 0x2bbe4c982330d3d1aae3e882330f6d1a9e5d2882e8d371aac35386790d521a6c2468aee8e271c4c3a9878f11152fce385874b0f0e222a5f8c7cb0fc608f43d84bef900a08b43e14b8f8f4a08cc3df4a1987be2e3c0898a1897db20343e582430f612fae25c8a4897d312dc3504b3f87be2cfa5c4cb8904b523ce12f88f297cf15942ad81d903f12d8642487c7091a2d825f2c6e30f4a1efc11e87d697c7202411287de97c312e43504bdf89c61f925acc8cf1675219e2c1858110ce138c5754b3f96b2267c405857f12e62d6427187e096772cec59f4bdd8f5208a43ed4bdb900a08bc3d44bd9896613fa5ebc511154d2f560ad821494f719842fb839d040a080c53d4bd3840a176a09ec15502790576027815d115517ae2f5886e97a312ac52343e18586169a087c3e1021e10625e7c59b0b2e0a84288871c8e73080439c498f91a623d44c788929473044c51c4bcd8b9e07bc27985290ab900ce0198976976f2edc40a431d8ac60c742ae453d857a14f257bc93b00352a3e15e8a438b6614cc2d249ad80121a9a4d1c5bf13410f0625b83c113dd259e0f881590ee124d617c8054924b0e54492438580220e122f7c51b0bdd003e03c800e83bb0a444d640658a6a2a3c48c85a3082201940ee84df15ee0d3c031837508fd170e2e189350d3a27fa32dc5c70cb6259c46c47498e92290a1c2c7491345058e3a483848067173c0b1400f801e00ca542c483039d109e2468a84884b109c2124169890e05a2551c40d154506160f8818496bb092c5ae4b0384162c0a023c1c7008d043608684189797145c0b78af2979302140ce4bc78aca24a41cd418b8e52056c0c7818b03d605fa5e2c48d13152ef65de87ac8e5305543944bc3888217a25e0c18f031607b40bf4bbf82aa0eaa5dec80904761f7a2bcc5cd08570efc2bc416383ee06340c781370386058c17081c508552eee2db8572977320545db87ea813f035c04f49bb890e26ea449c893042d2ede11d87b8942710e45094bb5891a1f220dac7eb036a1f4a5d9c7b7102608ec3f44bb185e6209a46ac2f3042e0854045813f11a92ebe09b802c975b08b44074bab855a1fc25d4c95f0fd52e9e4108513104d2e964188513106d2e8e1cb828e97430af415f86ac973f212c08987b2973b08c440740d981b2015222ac34308a92a8e2de8aa2973701cc03882c48103149427980809733204c11687d081032bdc26c808108c92e5e11787b4972b08b43e74b9380121a5a433cb3910cd2e46118880a9433106440489050fe9047e1de809d023e286255ec171157904f60d1813c971f1e8c3d289050f6d2e362e2859305c2047449042098412174a5c5c3af08692e260ee8258884b07bc2948424970f09fc15b82dc830b055c0c24b8580f601e420f475994621d625c1c1f70b9e0a3c16c4a3189de28c2108c457042216025c0ca590bd92dfe2e788de96fb048c17046b580160f7c35a46559392163a20dc655083503ce15480f296f31b3c2778b78883721f41c4810d08352dee2768b7516f321e43414b3f967e166a3acca4d0eb12dde29481ef056e109416e499d89de267256cc389083d26fe1fe83ff10fa17641f282750b0505a60b4851f15b111561a384548d4b23d448784ed0d4a26fa237c027004a11ba50ec22d10150bbe28f8a1c84f309e41774ab587c62ad20b0c1b902c103ce1f480f296eb0bd4276845496e7173c4acc12312b12dc61cc83af08592dbe0a389ba843b027410e4b6d84561f625b5c26b03fa09325b4c2350f792d365a6886c96cf205c1ef881a96cb14c42b0493d927a16625b1c3b3125d2d3e15b8b4e84ef09dc2c14b618f8e27944254b0184b2096c0ee81a690e321c45804b5f902209c43f34b5d855a0a8a5adc16b0f852d663f28973101d2d5e017802b07592d5611387cc96a71f4c116881496a308c440a47058fd21c143e84b399672212a5a7c1ef05b92cee2cb851316752d361538810969724e44054a2d8e4a28b43f34b3396661f3a5a4c231046a1efa5a3c37106fe1582580cb010fcd2d162d98a10964314cc2dd8b20968708940334b4190ca08ac3f2417782ee002259fc2a71019266640582a71331086609f8218967b202c271880e967724e44074b3987be20c23cac82f0f8620143ca883094cf0efc5334b378f96203411c87e2966b21e422a4b2b96562182599c22d10210a9615289049637160c58d87d512e61fb2598c885165216620e5c7ff0fea0f7c3f841bf837e0a7a0cec251049e072c0ce40d581b20352597c7490f052cb655b814a9283250406889d694e729cc2b64b2b87be2122594c2a70fd92c9e0cf84d88f1307ec3c44b25846a1f4a591c2370f712c860f78560963f08ac3f0410382061de258ec30f075923e647c856c84370394073821a962b01c458a4b1b84d609943eb4b198fee24144054b17851e085a0ebc1e503ad2c5603982c8962717044d04b11850a086a587c2370f5d2c360f284d696172c144364b0988821cd45444b078a26167a4afc95f0fc52c1611587ea960721c4580c22510212bfe118880495fb17142b04afb8c4615a257cc2c1058600224ccc7c910a62154544899913c92bde0f281dd09b12bd62e78560926307f44984941928215b2579c44108d92bae575882c946f28dc4324af190aa144c4294aef82d627724f8c9f110aa11044294aed9292) (ReplayFast.packedGroup 6 0xbc00b83bb0ef20ed41d689ef08250076004800b003a1a5c179894d00ce007c2df85c90b660c9452d8ae10d6a18f4131c9951595007e488894d00ce08b44c9401d8012002c188894d005e0a7c255807d0e8a260c3b684ff149e0c941eb801d17a21aa434d88d10882264c246831100ce0024014800d003e098c288898b0d0a234c47a838b0cce0e741f4857f04060bac2ed8c1c8d3700242e485b314b62b841fc869a803b00240058745129a260c3b684ab09fe293c19283d700ce0ba400e835106b20e74029865d17ce233c2e485b314b62b2c5704a4f895616fc280845f003a0d440298be693072d0c4a6c0490012005c4a685cb13422bba4a6c4b911950eee1dd84b714bd23ce1cc83208cf319e43cfc23100cd19e62b684810012005c024879f00fa122c46586788f3f002400b8049046a1e7a2b7c5010add1ace2e286b28ee30bcc4eb4719882a0024014800d003e005c024800b0d6a1c6449c859b056a019c1598771130e08d403e879f95be19e23b8c6b10d72178c47a86770dc21a0c2c186d915cd1c6600486d30da2178c47a856d133e2a4c354464f909e2a945db464391ce2e622cec3af06160eb2263c35106ae10ca22dc3b7006a029c4a6802e889b118c1ce4263863a098c55d436784be2a0a0ffc2930a021c62092c42d086a03840924045865e1454267400391ea234c541857f073a06cc06783450bda177402286070c861a641b380030132083c0ff87710ccd000e001808708990d9e469839d068a18fc17982eb09e207fc04c8087010a199c2638a5083ff234c1ce83450f3e07fc2e9431b8006021452883c506ce0cd2131c39b00a607e2130c26304c108662ce89831802293c61286fd06360ed4617821911e6213a10ccb0b165e15fc362867f0cc208641fc883717620e7210cc829103220ec41f864f05e610ec045821908b52cbe43783f910852c2e2e083f90935167618d8983093e293c61286fd118216744158805106a29243d48113083219cc47a8c2f1615167618d8983093e293c61286fd118230b42ce83b511e71bf418d8847149e3094617884b13da247c594459d893e230418d8c25149e30042ce881514920ed43dc8bb11855167624f88c106361bf46128a4f130630b447988d30cc219cc3628419082e15fc1a0849f11820c6c37e8c25149e260c61686610d8a160c0d988d30ce62cbc32e8635119e2924617849b173e0f0c19789ed09861d2c385880b01e61672617c49f075208fa5cfcb9f101d23ce24f88c106361bf46128a4f130630b452483b5073a30bc179880b0f5e23cc41d4c2f90061e9c40c88f382262a0420c808b0ce623cc10b4a3990161ebc51c8b18985b213c4098a49076a1edc2318c2b8226106433a8c298cc20e72613c66b0d8a1b4c1e183c50e921e02388c71110dd309637e89831549308e4678aca976f1edc409886f1086044c1fc891515952ebe3718b8e96af08bc3d64b29905622041ce4b0b905a27b441846fd893e2342151c2a316ba2ca22e0c6fd10dd126e41d884309c620fa231c82505e6216218dc31b182e127c2e081550286151c50383aa8637126c24f85c102aa118c2b8831b0755126e2e081550286151c24d4abd90260f5c402496183b2258214fcc170a5a0a7a2e0c49f0b811e062bf8583067a0e8606489c68067082c5858661106e0c445d8803310a20e841ce809507be1ee44d1886e80670c445d8885b04162af43c0881510c600cc24f857903692af61658bb7085608e43e94781906e198433f8439090a22bc0a387d308561e043dc4aa58eea210c42783cd106922fe2028aa48ee304a422284f083ff295c0ff84f10e43111c333418b806a07dc56f8baf0ee100ae1db802a82ff261c459891a805b00d40bf818c805700ac01a85fb023200b4390818b16ad1c86016802b154900b601a802d09761c82016c02b0bf6046401a818b005e00d401585fb023200b40c5c14f157a0022016c035005a22fc25d818b05f900ae25d802a830b061402a402b814e0edc01a802b129b053c394894d00120c1c17e4c218b76237a0f5c07300de07ac0c6806305ad0dce1b9837f08690c5e04380cf1111003e33188d30c8e19cc18b800f083d11fe017847e976320dc5d8885a9827304c4194c1f893a297260ec4e909d617c2354c0090d51306e48381e50b4515062a085a29833046416f45058a0a157a60bc49708e9305609d817882ff1dc409b817e94eb14ac53a41b982b6119a0d3c1b9034d304e41182f310ad22064158881108d304611887ec82b3056402a426184c2176214fc4990ec9037e16c82df04fe0a3c0e380df053d303e604881f181b123c4294c038952300a605c52b094211e21a1c22b046e1e8219fc15508c90c8e1a1833f082d07ce01b832282af07cc0ab818e92f70e0c4bd4c098906122440e41bf85b606fc16f4491892208d43e44c0782320b5a602c86510ae138c4354491891e12443e04c0382ea11e2600c5b30ea92ffe27081d693d70af44f545398a72137a4b4c969001126c64d8859683b307640ea847685f71d9403182fb08ed1706016802f08f5161e2e085868ecb11ec3b28474974f2e9c40f442b8b9212e42154bfd87622fee2e4857497f3027c12d4bb5888213424adc95b176a2072019c5c9097200cc2158038976b2ed44294bf78b3624ec2c04bf581ba0b825d2c2bb0b4d)) (q (ReplayFast.packedGroup 6 0x1bc407480dd09562afc5f240e9809a0fbc552865d11a6198431a86730d8a0f0c1e284191636220c2c1832b016a0424270825f13c203a412d8b3f027212ac455425d954a1dac39786ef0fae1e843ee87df0fb61f643f587e907f2260c33a86730cc223d404782730b0506d62e588ed17fa01344748705009206d41658aa5136209743b5872f0dde1e843ef87db0fb21f841fc8005111e0e84330810f184d097647489b117fa01343828049036a097411387bd147a1f1a12ec8e913622ff40268705009206d44f483a9154a01ac1d38bf1093e251411f876508f60ae409d89f704ba097c05a858707f2219c29e83c48b0f1eb411e87c6874f23a44d88bfd009a2a94024806b0eda11a40da83f9074e1b4c33089c101bb25d41ce80dd0f5d0e9e5f881b5179e165c0da851316a90d3e25c88d080931b8c600834f0b660e9c1d88049080e26d43be8b9b16390e9e026806b0dc630041a785b30b7e2be42ba83a7113a24442c38b368b7f103c2df434f869e103c39e4587954a1e245d98b1b0d8a1afc3308bbd1786161a1a7c34f0e7b16cc2d3434f8822290c005419f80d6067c1a746e38dc610442078a8f00151b8e2db85e78b4e0afc15e800b0b7f14c42d145878b0e20c2226c44d106d161e3d9883f12c61f92285c32f13b501364d1804d130212e43e182330f510136371804d0762235a026c6e31626262c28586e3130212dc24f84b917e201343c481fb0b0e25c43ec83cb120101364c084b9093e12dc2858bf1131610e402681b513621b8c2df86670bce1a141e583cd0e7a2d8440d498b8a1627ca2f3c98b130212dc28585ff1416179c4408a4f13e5142e4c086e30b7e142a1f5c3eb11b1293e17980dd1032258c3ec46e39346260425c8b8f1346260425c86e2947f08b4403450b8526142c2c646798cf220a2507cbab106d27ce4c587e11316260425c82270f9127be1798263879a098a4f5c7c504661eaa4d8c7c5044e1f724d7c07100de150a4d6c5a5020a168a12cc0db04b1264e1568b069317140425585bf024d07560f181d50ab9260e3ef84230fad25362db89bc9283048c2e782e0927f0d6c0e286c11152143a477c1ef057a0b7a16ac55f05aa156a46dc7cd09c61f22465c123077a10da06ec0dd0f5122f614985558b8e164a14fc3b1053d143604e8a3e8a170a4c490855517ea085a0fcc1f90abd0a6628682990536142c2c7450d8b5e14322c7c69d152914362c6858f0a1a1a723ddc31915d1102e20587ba801b0d5c00647bb881a002a294c5270a52002a3cfc7bb0afd14de29b88bc869f136426f834f066d1de603e82148edb172c4d087ad11d21f1c11e87de8e8b0414005444d879a21121d0c6750ce6198447a863f089a223c47780a30afe2a0c1e2878707410b1e12d825701fe0b1a38ccab115951bc63ee880710721aec3d546b585860b0400546ad83f611f2354c3f9135d023e540839d0146024c04786f08d3f0f443dd89f48d370afc15e800a8d2f127427f44d3869e0dd4269467987f220aa336c85b108e0fe441d445d88ba1c2a31ec2b904ad061e15c800a80db128c0c3406b80d201b4035800a89a7134c23a411790da18f408b84f70d8208dc58282310f72205408e828f11bd045e29184a30c7a156c08b84d70e360db231ec63d10da17145a8463d90de045c2e8863d09e6216c270885110da29ac41384fb0d6223d44fa88448c7b128c0fb8349022e148c2af847506de1c6c1cd43498a4613dc2af834909ad045e43681170b9e2d421c3c9450015045e436811703ee2d420d2c4f7072e156a08bc4a30a4621b450781170a46137c1ba823e822f128c2918563072215743608387001613e45078477022e05cc5a8806f034a18ce13f82b905b90b9e41983d7108106b6297852d001504ce319866b0d8a093c12683c30b0a04cc173833d035a1d4230ec86b136221b230ac5bd13d517ee20784110616300c00545718a561c6a1e4c203040a176c19883c88a7b18d435f453b896a13fa27dc48f0ad9104e208840f001507462cb81d10b350eee2598bba864b18742eb80bb03390a7e2da8570831b13ec093c58b08be0d5c49f40dd85e61e9a03ec21702c22fe203ac5b70a7a14ec4f9801c8093101c60d402989d215fa00fc2891389003627d8614801700244c9801d046a1ab2004c009003a1e7c35640098012003452d800b15c2007c1fc863c803f002400f80290cda263434b800d14b60074356800b15c201d438c832480530074356800d14b6002c57080090cf21abc46782ad11c618f200fc01d15821ab200bc6d900c21062005c009002e012400584811195002e00e86ad0ada01240068009005e002c03e81f7181616ec251852b0639002e00f80290d62234c3a2800d14b6002434f812700a2037458b800b12c61db200fc01f135a1ac447a88d30e8a003452d8009031a1a7c00589630eda01d41928a8304be30820c6c779076e17ea014c01f135a12ec23481f70059007e35888d30e8a003452d800900160f341ce82f3172607dc257801e801b0024005818d135a0074356829f00fa12240fb8181005200342b686b1121e234c00f84af0e8a1a5c21c85d505e6199c457822b03620e744a0820307aa2cb214fc009002e012456f418d801200bc00b83af073212ec193406783ee12ec46d401f8012005c024818c803b00744d684b70012) (q (ReplayFast.packedGroup 6 0x1e8c2bd80030a56170446d837101421bb411b876f031619621b8c57b0742126a050c57b000613ec2b68b1f0dda08dc050806b08e61f92122c37111b613842e7811b111207dc2b2839704560b8414787648007236c2bd84e100061e8c2e78244881b103443b400391b613842bd80030b8216ec122caa70dd9000e2bd849b11b615ec27083d107421bb411b81f70cb2157c0c583830ede091427d86730e961c2c3c380030ef90e861fc83d10d5e1ae42f188cf0cee1b8436c876c86e30dc400588db12890dc60d684e111b6220c3d1857b06e2170446e849b07f20f4416581ef0abe0e0c12286ed046e08ac0ba86590ed21dbc1d0877c86e316ec1b8882091bb15ec27088db11061e8c24d81ad07f2006c36b86770f4613842bd86ed03ee157c1c1824491b715ec25186ec8edb232415a876c91af1fec27187f6919313b42748854917f1014204800a8edb07443b648a59812303244ec5bb16c922562ae89290a8522262bd86ec90bb214c271885c8ca3172c328442b89022a744e8410f8ad602ac3c3870b0e9615ec1dc888912ee10ac548880b0f4616cc3be8aeb0b82126c0878aca91170f5c00148898af6301444485c10b662682444c57b180a29e42bd8c05133212045244005800a017a441c5cf035a2a1c4104877857e16a2425c5cf080a1024410483f846e1962410c1ad001607bc2ae472184061c823f2c14f00d919b643b806a8b2b0d4c1cd40a18af6120427080a1180a08c42ca880b0b8216ec2958aa68b2b196424084e104622c7c40581f70b2a173c4a08ba30ac916562ca866d0fca165c28884748fcb2bac3be87870e161d2c2bd86d10006126a3d9c1ad0abd1e8e3d188468edb1db442a84ef0e251db627584e317e51bb63b686ed11b51e8e271884a8f130ef454c477d9062138c416476f9042138c40e476d8fa21bb63b686ed046a29e4602476d9732236c50e88db09c62eb23b2cbdf0fc11bb635588db046619663d984e30f5d192e2e7828f05b60b6409081f500a90dc62dd852b0ab60dc453a46418b7614ac4de447d925e2c84205440f9256147453f43dd8a3a23221e0c4a303ee2a9c2af85cf06d90efe20182ab0b350e2609185cf11f50c8e02f87fd04621fb402f87fd045608dc5b487d500561e8a02fc38900be1fb4191822d14fa1ef2191c3b90f460c8c3f6838980be0e1624f88c086470c8c11d87d48647086402f415f826e057a17bc3bf0ae9043e00186d080bf0bdc3f6832300be2004172810e80bf0bdc3f683850fea1fc43f983f915961b4c330805e870b043c1aec3b105e90bde210810e85eb12ac45b410f8ff21fcc17b880106ba1fdc3f887a3021e10e4379876f0e66013453487ff0fda0f5c17a857f07d2267427685f10bb229ec36989850dda2cc420188dc821f1fd41e683f9070a0b2c3fc84390de61dbc399810f056a26140e885fd009a29ec3ff86750d8a1b843b28c270f1211f2087c3f9079a1b4c36886d714f618fc1c586770c1a0f14087810b01790e163fa87ed15621bb21aec2f710021fc43f987f714f21fb41dc8bfb0fea0f3456586d30cc2292444784b70fdd0c8e11287d485ef1df43fb87f30fe201343ff83d70b661fbc17987f905a20e7427084e30cba1fec31a889d0a4a0fdc2d283c306562c3420742e5895627f202fc3cd073a0ba402687ff04321fe402f87ef05e61fdc2558bd10ff6110452488c10f461fb408984190cea19cc338899711ea18fc467857f0786279c261880114062f143de405f882a01343ff83110fea0f44379876f04321fe402f865d11a6198431a86730d8a1b841e184170b0615fc19e835d036609a202fc04d0ffe1fd41e8839d096e0c4402f83850d7e1b2431a86770786105c19182e506ba0bdc3208388870b1fdc3ff87f507a20e7418dc2e90afe138422f405f809a1ffc3fa83d1073a2a0418886f30ede1db41ee82ed0fda0bd44f683e914c617b4304864b00be18fc33986d114320e141e089851001017e1e283c3063602f402f833485eb1fc41eb86c50d7e1b2433086350cee2a041ce82f305ea1fbc3f283c50786021406389b30fea043420b80bd06ba19623f2c7e513661fd23f2c3f910021df62d98a068edb1fc43f983d70eca1b14330839d05e6277c3f7476585960f5c10586f30ede160c2bf89ed09da1fec4e380cf01920e7c32e8635078a0fdc44e880107f229a43fa440f881e10444bf473d91560a4410e4729891e13ec44a86e48b3b1024053859c8e0b1a94542888a8de303c408a46cb87fe03c420c410b87fe042a001c8d300062a0235dc78d0d962daa1d4c01107510c5e0088316808b110402246a98a6a135a300c7c507ae1f0a2f5cabd100d04361e6810c803b104c1f0801c8b0f2b94417453d8e5201aa0e0c3af117d03861ad82db05b203840e0805487df0f4435442c780de0b1a1d4c3c50786031c1728888874f0aec16d4273879a0bcc249860084bb08a43d641e1871e0c9a0dac1e102f904ae29280dd880e168a050c06b114a0ea453e409589662afa024cbfd00920284035812b009a2a940da825d01ba20243d6882b1072213c4b9809515890376095804d04ba2a9406e88050f5220dc33c89ab10690376095804d04ba2a9413980dd10261edc59786ba84e71ee440a85eb123e25d206ec12b009a097406e83f9100e03a611d87aa81bb0134095825d154a) (ReplayFast.packedGroup 6 0x15c020803d007e26345f980770ef504a60488767045608dc118876b0ec61dcc09181f70b9e0e244a082a104be0a3c149827d072e1e5c065879b01a210cc1fb810517ee2ffc16440d187960d6c4e18adc81970e5c2e788ef057e102c005843306b6227204cc5cf03ee1ac435788f5119e16642cb82a111f6192c16c811b04be14a42c08099017f12bc4914077891e15b4179807681371ae433b8b848123024411687730b9626841198762812f13cc1554091846a1e4a046c581115a09bc136843f165900ce1b084188027004c1d880328027004c019c8e70839004e1da841d11d2023440a80130d8a0134437871112e5004e413841d002600ca046c827083a1fac41b8851089a013425c821910c613fc42d888f090a10e433088d50d8a0daa009c20b096629244748bb880030af4000809710da082c5824001812e2c0c115808d0002004c24d863111ea09ac3c6858303620d1c04882ad16d6026c0a388b109921d0204dc8f50f1a09ac2c183470002004c0984091812e18c4135857b03fa082c12580c307ca032c426824f0b9e048c15081be811b025c11582290f6901760918941072224a42b18a25008e1522000c62503fa09ac1098011093618c447a878d0b060d1c0688001089202342ee88b10c1e181c04882410cce1324126825101ea021402e80be8123126c47a826b0b061e341a3862503fa084c00880010892034404688b1057a025c318886d0cce0ab42648b6a811b08ac47a809703fa18c452082bd055a21b2000c62503fa09ac10988f50b0603443c683470022025c24d866700020904046875710ae04a45c0400183fa23d43c68003097e18941358213012e082c0008b1f10ad0176541809a800323d4135858301a21e341a38011093618c40fe8a5914ae17742fa860f0c0e1884000819d07ae23d413c878d0c6207f40488667017e03d45b5893100ba1af2098c49b03fa04c433342bd89ba23d43c684e10b1e0af425f800305ce16e4105872503ee12bc1d0855d0a66002c15f8a8a85cf23d41358583012e0b9a2c7c0971605161e3ab871710fd0af604b82bd0b0d10362068882857b13742dc8525048b294c15e82448b0f08ac4324579895e2a9a271c22b108104c60d88ab70261025e04b88f504d6138c4228a83106d138e06e84dd8af62a9447a89b880bb017405f444f8f5208f43e14097844a23d42bd80970bd626e204bc8f509ba025c2e68754812f089447a8097089e20ec40384dd09c608a43d544e3895615e226ec57b154a26e2227c097044a113c402882d095628f4478882a889f23d41358a82812f23d4135857b09ba1c3c417874f107a161c2c284e309da13bc24d86310c4a09ac0fe874114ae10f42278751033a025c30d44dd83fa10e4333449b89361dea25bc4a3154d01de35b864700ed126e47a89b907ae1dfa098c44f026112660f785cf0246250416f804703ad012e174804a86d7097c24c410d87f604321b2c30506ca0dac1e1443f887e081c2f444998e22160c43742a982d2147c1548686885713b45558b74861b13cc186439392762aca186c461061a117a17cc39305f20ca2186c6dd05f20c3220ecb5314f21f4c11987b886f3046c31940ff81fe0302186c4d909ba0de419b417780d611d423b830d02ed0ffe40383d110250c4624c845e8557148c26c429f889215ac3868483022e218a000c09b00022f2213bc3d104ed0a562d185a50582104a134c40b07c2002a117c2850ef1088614a858e8207079408140dd8b6a0ec406e829f080e14cc298854b001610d407d890681bb16d406e420f8236002a047c3d7011d03c636286d3056a17ba001c57b01423014001865901e21dbc043c4b71491000e3be80f10ede15ec0508c05096e0ed445b857b010e2cf410785c10006126c1eb87a307f2044c20c8b590ce1083e2bd80a1180a16cc0788a070edd043e1558a1681e315ec0788c050143021c05040f1810e2cf4078822f0cb100762d98b450b7e0072078c57b0936021c59e8003021e0ee42ba85b30b921df42e089ef0f45021e2bd8087180a172c48886ec813315ec0438c050132170424d83f914d21e8a04cc57b010e1b8c6024087846e0264043877c8133000c10780990906169c4e840998ada10ac2bd85c1041e000c4f886b10d6e1abc35c85e30d12233c33b846f013221543808a890442199a04cc0990f4615ec21585c1041e1e4447a83111286232427184ef0f1e09a4078870507ca03342c14269950a1e4413483ff0e0a17e41f2865315b109a637082690839169e587802b163d10ae2dd800309c2169c215856d0b7618145d288d701321e8c2bd849b07a21ac447a89b90eca263c3be45a78c0a16ec1c7869b0b4d18162bd85bb09c2104c0f785330aba12ec376447d8b9e07dc1cc892688e70f6c50d420f8006217204cc83f0efa02641fb81230156173c270857b0936021c1cc83bd08fa170410786bf1506097c46f86ec841f15ec46785970a22019c37640998156173c4ac80878ede15ec00188a50ada1ac447a88d313e2250c24d8a8307ae2a0453989d7019e021c10782f3013221543c3860518390e861c8889c800715ec0018c0508e617243d185cb167a0e842e0877d04322cfc24d876d98461afa239c57b00061d5460243a18af6000c6008c0486e316e450882458816168a001c003014308c459e4003848a))))) (q (q (q (ReplayFast.packedGroup 6 0x84e01080090a4107f600480210519058e0108162828b0084004814483e70084004873080c3008403041dd80421d220dfc0210bad06c601085da833b00842e941998042002443e418d804200242fe417f801200842fc4153804200242ef4149801217720a3c0090be9035600485f0814300242ec409b801217b2048c0210012066203dc7e1101608e43e4405b877a07ca02cc2010ff9015e43687fd10be215c21c8738808316ec44382bb0082035408c80c0808309f41d34017804207443708016804708d40114027877a048c54c8399125e126445f40238056008c020806b004e1f444ab821503ba022c0a9805500b615b435888d30056016402b835506b61f1c2e388ca80b700ac240807b13a1009e03580410046016c01386b10ada120403dc30b129611ea013c05b005623d4013857f14d60282013c0270f85016e01587c901561f2c4c386b1001200843e186eb11161f1202cc7c50f86015c540839f0f8e1f441e588bc80af1f0c44687c48083008c10a802582aa01aa011c02b04fa1ef41008023051e00ac14987d10522097c01286c51152178c2b68481117100963008582804700ac14987d1051e097c3e180230f9a00942b686b111ea160c013c3cb07be1f1c0918788804b12044e88523072a13dc16a40238f9219f421d8a64804301643ab807b004a01643ab80910e7e1adc32380570e9e052439586af026e1cec010874b0c4e008a010c0590eae0084013809a804b052439580590eae016c39d856d091e1d2c04880570e9e128c02c875704561cbc0ad873c8047052439580410ebe01643ab80250046088c1158733131a1cba02dc1490e5601643ab805b0e6e00ac0a3405b80b2016a0a4c059046a1d5a098c94911c5010602c8757008201643ab8131028f08ac397413180ae1d3c098813789520c2c33641318e7e04dc02c87570042009c39d8131073a198c32383150902123c3a5815b075504de3a180570e9e0f2c1e683d70e8e1d6c20385af1476162c2a089190caa002c1aa80fb086504c602b874f05d20bcc4ea874a8137123c3a6405981361c9c098873700b2090c395405980ae1d3c02c88fe826323a404d872700ae1d3c395823d04321cba04dc9a100b3015c3a785cb04321cdc112872e80af016402b809b090215ca04dc05900ae026c21c88ed0e95026e237809b0e961a2c324805900ae00840138131097a1cec3a6873e82631cac02b8059134208cc393409b80ae01644d0872711ca08cc39540598eae016403dc2370e4d01660128027045608c411a872f0e6e1cac015812d0e761d2c604891b116613ea02bc09b00ae1d5c012802700b205fc3a5405980b21cbc29e80090892015c3ab807b0b8a1d6c2dd875f0b9e1d1c04d80250db612b439d874307f20f442b689dd0d621ae42f188f50cee1b842bf8583079e2592096cbd5025312bc0ad82911155026e03d80590e5e015c3ab84810912122c241873b0e561d2c0ad8bd5051e140c511409184621cda03dc73700ae016e118875680b3015c115875680af16cc3af80570e96009401385c90e8e016c289875300b2246c24284870e762f8439540598ebe0094011868d0d1218b436a805904461cca02cc06b00b22f3a02dc439004a009c23886890daa165c02cc3f90e85015e2558a490e4e015c39585cb04861cda02bc05717b21cba02bc2250b961cda003c15b000e119a020c2350e5500fe1018bd2801b13d402685c5116a1f9c0068057007e01042c6405789ea17142c6852309ea135c2e2889b11b1003627a85c5116a013442b858b118a063446c84af069a003201fc04d09ea1714411858d009a171441982f310be10e427a88b50fce0a0c3fe81fd00ae00fc0fb85e90f9e19ec4d24057809a0a0c3fe88d90b8a20cc27a88b50fce07f4179885f08720e5c1f68a0a807f002402682830ffa236401e85c5106613d445a87e703fa0ce412f885f090a0bcc21c84bf0e2e1d5c01f8afd10da14443a085e90ad21a1433d862307ba11ac2368459060204b40a48751064a0abc127404191b213d40268395044e1f3c25d8a9e807f23642e284f50a4a226c26b403d809a2102007c3e70e590026007878302521dcc00487930ef61dfc1e68b850cea19cc026866111ea1e5c5408a8312e6022c12f82170ed5003e00780090b921e4a007c1290ee600243c9805700b200fc02d803d008202443b384bd11ca1ddc5f9877b0efe003c3c183b11521003e179805700b200fc02d803d0082026c3748485012201ec1e6800f111d04a60488767001223a43c9409b81221d9c0048793013623a43b9409b81221d9c0048793094e15dc004879307721d8c10c823b0ed501e6035813708c101de2dc8371142214c4134401983ee1da2004c00904621dca004c00904561daa004c1290f0602443b380090efe08dc3b1802b0eee01dc3cb80190262123c04e82910d861e1a03bc5bb05262434610401987a2026c2b64009801208dc3b1400982521e0c03b80910ece00ac3bb8147051e00243cb8079091e04c43c3815b043900260fb85c500320b8458a811d02320e6c004892103ad051e094878300ee02443b3802b0eee07dc028813100f21e5c14985c50a0e0b641708b8d162a04641a981d7001104c604887670902123c3c388a914b901e603c807b0ada1ae433b841f07be1dea03bc0910ece00ac3bb805b00b2) (ReplayFast.packedGroup 6 0x8e20dbc2c30582002c29884f5112e0ddc26d82550b1906d62df8a110016104c1f04185911e208a07dc391072e173c5c1828f11be03ec09080630309068e0fa863282fb0cb41ea83c282f71ae433b86af119e1b2a092c2d70ab20b6a088c111135100a61f1802881f300c4112880480e304940388409086a03e458e412580161014092416389b206dc2b0414780160e442028b62825f0bcc24986e480632ff401840ed82f605f40da81e30e39024e279807b80d6068c09e84d903c605f2008c01500220e8a018c005140616cc4d0803100ea2eba018c005003a017c03d803107be024c4f880030f15024e172800480f73004002c03d00f61b4c33086d1000a00c41ef839d09560f7c47a831a80f700c400983f9000a0f7c03d8093073a0ba45e884211675024e018800500f60f7c04984e113a60c42049c01307f207442cb859b07be27d434f86bf06d218d41e280f50332182c00d839f010f021406380bc80f7004c1fc83df0cba198431a86c50afe160c0d983c5019213841e1833d0656166c2cb81d101ea1444261836909ae1c4a002c07b012600f4002803100260fe416583df010e1b4c368866111ea18fc2bf83a90b060f0c1e2833d097e03240d9812f111e1bec40f8147087218ec2fb873903f609ea043c03100260fe41ef85970a22021c32e86610c6a1b141e1857f158e0ea2043c01300620fe42cb851107be03b4043866b0d8a2b22043c03107be004c1fc859701da12fc15a81d1010e207442980a30f220e740cc82eb0c9a19a419a83c30d3e185c27886c90366160a043c2b507f2074444786fb103e10e43c8808681db2e9c4478af0800b00c4009803d07f2024c03d83df08d2086407686c50d7e233c31a83c30656001400182b500360fbc2cd81d104260da4265818d0bee24b415e40058b96127c4748523047e240c26b84f70eba25840bc88a7000903b62e5849f0afe0ea427088e90a46240c2ad81d506da05e409d84da812701ec018803d0126004c1ef83f916960824447865d11a6198431a86730d8a0f1420c857f0b0603b40d9859b03a20b3437b816284132b2c4014093807a0f7c00986d111ea0ea425f85830afe06cc31f86d30cc20fe41e183c5067a0324097888f10060a94049805e825f1c2c18b409387be004c36888f507f2160c12f86d70cee1b4c330888f100609c421187d90f4e2fac04a4087851a063203dc989076a00c45f0803d0026021c049812f13be01ea09fc8cf0c6a184a097c3f907be27a4405813f1471024e5f08209010e0ed4049890b17d9024e0188be1010e0ed4009803d07f20f7c21c812f041627a439c805f027e1bdc3d287bf05562de4330800f073e0a3404980d4827f2b2c36888f506ce1de2097c4390062004c01e89df07be04bc09f4209894a1a82097c3df025e1ab43d2413f87f21e8438c87d6825f0f7c3b6897280632fa40188a79025d00c6097825d0fbe1eb440d87070842086447488471102256c42487c70eea10e40188b290d020b4432e8663027e050427686470c060d7c213805f0412194a097cbe3025e20242558a4916ad04be10588090432212401e87750486004c423881b090a10e421588810e0e2ca416886811426197433084ef025e233c3628985077e0fa41b58291055205fa121c5b314061f1c4d082430f590f261fc891500350c3e026829b861e0a6a1bcc6d10c7e1b4c33083d9073e031c1e24363906a2a94447429b86c60ee4355837906c60ec414d88e90c9d0de61dc8363853600f41bc883508c621bc2ba85cb0b92204c131884e84c30d8c13043798956292425588c10956234414d864e861f0ed448586428613076c60a429b8dc627f425c8b9883c305fc1cd40f386120782074caf507220e5c1bc800a812b085c10a816104b60b1c06b80c080fb09f43018a6700f900f601e87c5147e00f42e589a113d500f62b5803d012a0d3c5524095905212e404a8a490f55025604a829b1085025604a8be11031025611487dd012a20ec38188e91222280c10c88070b92004c41e883908721bd42428b7b09de03a433a86730ce2265c47a88cf081e0dac079810f0b32147c0bf40e98dea13bc242843916f6044c1798423146603a41ce42e793221662074c65d0cc2233c362824101e62aa204ac8ed012a172c4034095895629243d5809504861f1204ac4b305ce025407487dd02b60c3c01c821917810c3e2598a4881d312cc52480e885cf12cc350429b8ad600f2072c0e50536085a0cbc8d90aa906560cb819505cd099e038830e83f301cc29881f884c305fc133424f84c2093a0dec04f0a0a06f445543ab930e2c3a1d4c0030afd0e9e02c85e8873713ac274809a86e30554301436b933a0fa404d4361921a237a00bc675002d0d56502882e855719ac36286d3078a0f0c00d82aa868f067404d4339809a2092046c3150da100fe0bf809a8043008401f400980120232192c0090b0d0c5e00488b0862b0084004888a81e3008400480f085cf0024010850a85ab00240108704857f008400483a8857b002401083c884c30024130413380420024099408f8042002404742af8042002418b42ab80121e02148c00916590a360108a7a841300841044279801200843ac4269801218e2128c0210012106a079c021001203ca120c009004226fa11ec02100121d4211dc021001229da11cc009138d)) (q (ReplayFast.packedGroup 6 0x17c4aa89030902028443588570ffa1c8c41189050d8a198400940a1814215b435888f505962a944828b190fe2024c3f740a190b2209427d86b111a60d8a032c4f90142032c032855109a6240c2d888a08197001405084e1012a01c4040805f001208c4435885710be032c21c83a70d7d032e56189f50fe90286050823101010286002805f10ae1494050843910be22440da8551016b035c1c340a1800a0254435800900be1384038884d13ea1afc31a86c50cc21c8c42b84f70a4a1e140da855703f61f9c14280a10b561ad405a84d5070220cc1838184816b096c05a83c70656137a050c4130b422802040c005012a02041548810812b14942d684f503be1784050809511b102862d681df0142032c29280e7053a06ec27e40a189ea16b4292858d12fa272404ac34d09ad024e24787708103024c15483ff00be202c0408525012a2034535880309f61ac4469888f1009025640983ff090627342708030812701c4154880881030aa4049805f01022034405848f14d6200a049c05f00e2020440688090fda204c004856d0d6223d4466881304da01c440483ff00be202c37b80090d621abc47a89f509c213b4354832b040218fc21f83c70cce10f411e40819016120c21c87ed00f708045394075800a28545cb881080e316e4095405f8a4a017c039806f033d017e29284f309ae00c420985ab00be0d2c040405f8a4a16ac279803105522e6a026c25d006301fc0354013911e20ca002c07114f201ec0188bfd00e201d410582cb000a017c37f882b0f5201342e584211182244410c829b06aa20b424087c3105e1dd404980130cf20c0c0ea867f132e0bc4367816915ee001402f8a4d04f202842cd81990dae19dc0854093855201c203ac075070a01c203ac07b012610543ed882f00e2001402f80dd105a013414d8aa504d6025403a80030b0a1b1433f89a711d21f0a04ac07b0fb6025404940dd80f6024c3ed8071012a29541dd844e812b001402f841500e2004c474833a812701ec41583b100f61f6c0388977044e1f0a018cbe9102e00c419c407180e2013414d803117b501c65f5807080fb13440ca84ce80e3013414d803117dd01261fe8302803b04e40d3400580920014026829b000600c4038801d002601f43538829105a0fbc3ca8a69105501f61a7807b08862014004882b000a0124026801d0536004c0018ad0800b0d7403e898900e20124026801d0536004c0028679106220bc3e1881716b612344ee407d80fa01345ec829b00622f7203ec4b1012601f4187409387720bd203ec3b9114600c4038882f16b61f0c40b8071006220bc246804910620074009867913b901c6038807b80620c3a038c30f180215ec03888050012004c37e882b154a2b2c36888f5043225cc3ed407188861f0c328881700e2124c03e407180e2013414d86fd154a004c33c882b04321f6c22187c3009220c437f807b00fb1084416407b8f322dbc33f80f080e30aec2db88fc809301241ae8049069e0124187803100e220bc29185c9093e069423a816108ed01c6024830f00621f0c41680dd002611a42e4807b01f220144d987db15a60bdc2888779076208bc14384f7072e03f42b0807103a609ea03dc049061e00c43e1807d00f50126026829b0062024c22187c30092025403dc2270fb50126255804d053600c4049844301fe11a4279807b14920c34024416186120dd426f40ff809a0a6c0188093105e03fc009867910560024291806b00fe2f3c2708aad0da103fe29a894c81af068453684d30a710256026829b0062024c221827d0c06085c0b0825b04ae035c07f4093803a013414d8031154a2014009867912721b4447a89730fb6160c12f86d70cee20ac10c8093012a2fac21187a881272f540494291900a0f34404427b86b60d3426d425d80be1ff20dbc01310d90356198832d068d00f655c80d4801300f442080090521033e2d681b4819714942d681b70b49002601e88410012032a066c1b30c6e194c34a827b0086033c06684f1074a0bcc019400984ba0022155c23b11090aa62dd82a9082614cc55042a98b76179a12ec03d10820974149c5c505260d82152c15514e1095614986b2848b28c416a42438b5a23f20cbc0031585061e2e78a21032d02fe0fb80be82530e64256855a8013002442140cb84561f72051c2b7030d026627680a0809716f430a8aa3048a14fc00540099052012c121803d108208c411b8235100e1eac3e28023024620641c481f716fe04a4147883b072e032c24788450f8a07dc02585cf04aa1fcc121820b007a2104381856d0d621abc48788d311ea026403385630ac2206425184e10146002441e40998a220262148c231100d095601e884104aa090c0258291007a21041188807024609f45bf4291807a0974420404b807a2104025825d846a1f12025c03d048621042bd8829154a097441d815b046208dc40387ab05221ac446988f50b0615fc12f84e10d86012c232429182b600f4420856d09021cf212ec243007a210412e848f103200f44208231046e201c01587aa84bb00f44208231100e00f441488410ada1ac4469857b154a090c1ce82f3103200ac12ac2370f55090e3ee803d09c508e60fb89408427033c134420985da114401085e883bb148c2af40178bc605ec00b41d58cea1b1436986e1082e15fc2c181dd0682) (q (ReplayFast.packedGroup 6 0xc257807901ba0f5c012824b003e03f427080b50192173c0fb847d1246225413f8b4f017a04840ac40c9836e13ac08580ff02c22b742cc82750da20e6c30482c280f3009403b801e804b037400f80fd0216138412e805902a205e40c280f70192002403c83d7016a110435185ff0d0a185c012815503ee04b41d080d702d208a41c480ca82ab0374095816b133611c4240848d05fe03c41cc815f00b5009628a85170986009452840c9836e05e407b818502a2016412e801f01fa13840c484971106055422284470982132424b82ad110a037408584e10da61b44330863104a60934064857d08be0e6c174819d010a0e8a0aac0eb021615a42fb86230da605541568253049a0324155839a831309740db82ad01fa016458480b483070a3c1cb8b6282f3054400f805904ba03f40bc8095034a00242708183055a06dc11085e0830717dc36985690c46139c272810b09c2060c129824d019202e412f809b0bc20aac0db418382aa0aa40db41558bee1b4c0aa4179803e196c0a84155898a22120a8c1db003e05442e1818482a313840a889370255054611680fe81cf048c0a440bd8b9e289c25781f70af200e444a81e3031101e624b840c804b02dc05c81e0803f00940db82a9000f03fc01281b7017a0254270801f01ee16b42b789c501ce0fc40da8589045a04ac2578006803f02f400f807902a202540aa80d701fa002403c801f017a025408880dd079a03fc05a844109c202840ad846702bf0ba4505415581fe12bc05041518012037407f80fd016a110413880e280f302f404a8025036e13840a88497028609ec295845f182e05541b7807882ab06f42af818302bd054605e8095004a06dc27080c7983e125c0a1827b0a56117c0aa8a0902f2305c0fc81d90abe01e618c896a804b02f404a84e1018e01e401280d680f301e410581d280f302f404a80c7035213840b6849d128a002c0a8849d00f10546036815100d1049e04a849d01ee171409341a9817a031c04a84e1183e076a0b6c49d0a5e05d40f684790abe1eec22f40c7803e03f405a80c70011035600089128183125c0d4806a80cb08a4065401f81ba044400f83cd0011007e03280f7003e06dc10a811102c2030432e88cf0112166a060c39f041a035c449828900b1019600f8215017a03f427084eb09d20b1408883df036e025407e80d7004a02d4002816100ca2b74095825f17a901960db8161040605ac0608a88804b00940a1401f80b202f4088821501fe007c0fd80d70012042c07e83cd012a13841258203040a01941ce82e9067e01aa032c4eb0cba198431a86c507d20e6c06a860900c9007e05e809501ee05b400f8058842b016405e809503f6035c0eac37100d505b60fd80d6829308cc06540f58902125c0a440e587f20752060c6d30da219844cb88f5073e0e74484858305c60aba05ec0bd03f6035c166825d089206142708591051205b410a80e501ea030412dc25b171200720a4c9e5016903d6037801d0535031e08883f90ec102f616680dd01fa05b40048111087619941e681b707f2139c272843b02160e7c2fb866b078a031c0a4860f0bee19ac36983c3078a130c04280bd01ea167a14ac5c505060a5453085930a5a1652166c16d036e044404480fd02da0b32167c43b0f390b3612781b6858b089407f42958b8a12da127c43b0e7108f602c889e840f18fc1e9416d81ba044400483cd089203f40c285ad09ce139421d810b040e1444299852b0a6202d40058411055206d437c80ff04ba01641508667141615a42fb8a130d0a114c17686230cd624740b68365047a093c32242078b5a081c1fb85a2840f044400483cd0b5a139c272843b0216138415482950b4a26b412e82c5040e075c3398a2e840f18fc10383310785081e31f8667078a081c11e41f98a7e305c1bd836f0b52307c24b815d03f10b1e15481da858718fc39086a3040a035403242c18ada0f5c43d42bd86860e240e940e394ca2a0a056c2e101c602b2099c5670265017e1f2805e81a30d4c068429f8af6219a02ec5cf00b909660738258853b2bfc06e429b8c7a0b1a02dc05b063d062e254818a81e7128407940e1808e0382142c4b512cd09ee295824684f30a7c0db426d924224fa08bc013022d09ae5b680f084af2c7c04a422f943e0372113cb6904b9086658281b681df03bc0304217875608dc3d84005800a28da0efc0051681076e002887083a7001451641bb800a0e9a02cc00500b1069e002832480af001402b41a5800a291208bc005022d067e002861c832b00146094185800a30120b4c005174105860028b4c827700145af4139800a25ba095c0050f9d0446002884c8217001438b40ff800a204207ec00510c903e600285d081ef001443540f1800a208a06ec0051065035e00287e6819700143da40b5800a217a04ac00510ad0206002884d10d6004c0db808101130fe40044081802606dc49c800510660f7c36886d711ea19dc2c182cf083101961e183c701ee022202fc2750221004e0408231000a01c404a805f10ae004c0408065000a21ac39180050ffa241435f885f08720e9a032c0650a4a00c2050c2cb169201fe0028b94805f0014599401380ca1494009807f14da224401780b5094605e436f401380ca1aa429284d9002616c40ed813b00a60dd454d823e8027001404a80710102) (ReplayFast.packedGroup 6 0x324142802d03d6157c08e839500a9018611582c70fd61f8c03081df175215b435b86af0d12233c044c08915e501860e9822b058e1fac023825f00ca076c0fb89410fbe02ac16584bf011e01c43f4856d0d621abc35c88d311ea233c33b8791056a0bbc11781530d3205fc1ef8683036603342788a4d00c22b6a047c4bf03a608ac16387eb008e097c03281db03ee25043ef86ef059608bc2b680710d621adc35786b90fd2234c47a86a50d12233c33b83df0d062a143c882b509de05fc04d826f0199022610f8598810713ec35886b70d5e23d434488cf0b02160c15a84ef07ca0b52023c22f03a608ac16387eb0002019405581db059607dc02389410fbe01c43f483df0b061b1435f86c90bc6233c33b856d0db2120404187d501120b5c6038109083e0e0c2af80c9035a09ac4db87e28113074c11582c70fd6076c0fb800100ca0a8405182b915ba02fc288826b0abe26dc1b784750fc5020e2c186bf119e0ad436486770c5e0ab4100896d1132093428881cd0abe05fc1c18611083e031408a407183ee25043ef82c70fd617145c682e107960424337800907921f52023c22b058e1fac0ed80470fbe01c43f488d905061f54156808309020224576408383b617140e9822b058e1fac0fb800100ca023c553892506a2144413585990da6178c27d89b704ae272c3f14071845e08ac02387df03a60b1c3f581db03ee00041ef85830d8a1afc36485e3119e19dc2b684810112165c4bd8416808f08bc11581d3058e1fac000806503b60af42e781230542039c3f4804715060022023c6c50d7e178c467856d0b3212045eb400180ca074c0ed84e10002095c0fb80d90186011c135822b091e1fa403887df01062502038c04703a608ac0ed806501861fa4000825703ee036413584e109f61ac447a8683045d011e023811101be076c0e98065018603dc27080dd07be1a0c037cc290d89011e03281db03a6000412b80d703f6037c1d981f71282011c2e780f50712048c06c80f1018613840a6842f086e143c13f81050aa601c4164806f016a10e424289f881bf074c032800103b607dc06c8194818707dc49085c50185036601a84bb159e07140c74029921e23d4108400189e6076c0e98001068608ac16380290fd6257c0c58acd00d500a61178029000208ac16387eb03b60d0c15082ad0faa22a408e8281024900a60e9800104560d0c0ed82c70fd613840fb85010fd2166449e86d107be23d43ef858104be2502000c02903a6076c06b81fb0452032c06f821903ee1404454850309e603dc08e810103be032c27080d901460974000878d0d761b443628599099a17da06cc11d03ee138416b82df04be0a042a3858117ee097435f83f70d76233c06c81910b32002c0f3800481bf14040ed802902d2074c0fb85030b76037a06cc119180e029c0e380d9020d03d60f881c716f9030e14b8a2a805313840e981db03ee12bc28088a909e60b1c01480c301ae0444114805d0195030e0e981db03ee0d0c115805d0fbd00a610c81df0186074c25781db03ee01cc16580f5068608ac11b87e9128a00b413586ef0fc6257c24489b70d621adc35786b911ea1a3c34488cf0cee00a42c08bb517960ad40d581f281eb03dc07a800882030a8415682d704fe097207ac3ef128a0012075c16d0015005e35788cf07f20f4400b40e78b9e236414b828312420fac1cb8b1503ae1d140c3406f80de01cc17d40ad83ee2d8c1d98397086202b446c83f48193006425d81f703c6062c01640bf897607dc039838f0f6600b205ec1190359023e2e281f7153e141c49088d9145501961a1806501ad014e0d88656809f014c02783f480f3046c0d6405b8b9e02fa012c0d70b9e074c11484af03ee032c49480a30711007e0e4819a803b0024012801d01ee0a2c00f401d81ba0094125801f01fa042c270800309d60f5c03c81b7017a04ac06485cf003a0e6c304808f01ce048408d8883016a05ac16186850e02242424682ff01e20e642b2805b03ea24d2073c01f003a032407e810b09d6009412580dd00060f5c03c81b7017a04ac1cd8609011e138407580e7110615ec42581490572173c5b183b3072e10c412c83f481cf03f412583d7036e04ac04785cf021602d40a1816b058609fc3428b4f0e02123407881290a860ebc1b9408f8216125c07a80b505861a1200ec079036e0324075801f0b9e02f409580dd01fa13ac001857b004a042c27080c3003a02d4220810100aa0e5c0738143090212b407a899b01e21a140fd820311a6035c047827d01962d3c45f8b6282870e5c07e80b50882173c09581b7021615942ad81ef135e002c1bf837d098e016c078848d13362794101868516c6234c04780ca81cf039c09541018186014c0fa83f501ce040209dc399139d04062e78b870c662254074800b0a962d1c219401d8186007c06485cf0006009427084971106046c00e81a300a90076064801f00061384012849711060ae408d806f0b9e050c4e5801d0202131a075c01f0b9e000c07e810b09c214440028497110615742ad80eb03ea0e5c11d805501860e6a064c02f017b01e40db8003004a007c27084af017a001460f816d128a035c0058225019203fa05ec003095e01e40db80dd07ae009400f84e1017a307c0b68945001603240b0813b15b9032625785cf03ee046c4918632817b)))) (q (q (ReplayFast.packedGroup 6 0x22fa038c12100e102b60f7800a81430e64250855a813b0ebc1cc8b71086e109445f4087810e15b2049c5230123128c044c9d900d5021e18a86b080871674250804280e30a0403840078112001a006c0a30016046c16d4007801a001c0ff8000801b0284003800d010e02840d280fd012a06dc05080dd02220274095810b0002002404983cd07f2016412e80470bee17cc28d85190cd605f41e9809107860f1419880bb0172069c0a28167026902860438007000207fc003800101260954004809d046a1f243e387d30f9a1ef41fc824e8127001c12a85c5012502760008293000d021e154800680e3028c16e4065823a02740594063879a04fa017c7f70fe217543f74007805e0b1c003402f800e004c0328063016a001c004808700b20374017829902220f3407f80fd088208b4505812b05d214040144063800e00bc14c80ac805f001c0098065012a018c05a8439000e002406e85c302220f3400e82d101e2021c01781bb0cba0e7c04585ad13fe01d41db80350a1a02ba031c007002601942e18111012a03740038009003a06942d685bf0486278c082807100c604ac4aa827301e1019603280a0815b140406340a1800e004c5c880070b5a024c5ce85c3000e10ec11887ed046a08043df8a7300e2026e241880c812727fc14488e11242086c06d825a810f033c003c001000e021c4998050810f002400384f501120004043809301fe04440db80dd012a0fe41e6865f0e720284368409396ba026c41b885110b60f3413c8201012629cc413843914d6218a04dcaff0462202440583f901362bb42258738814318fc09c89170785021e0048089010e03fc08881b701ba09741e68acb05121b4c3308892810f3044144805110e6053c03540858a46091a03dc23110161fb4406848300bb10e403d4007810e022400380dd022201742808009079a06dc1fc80fd01fe042c0b0859b04c61b4c36886d705d2198431f868f0e4219dc4e5839f078a05f41e1810d016a001404282bf065e0cc422084d1037e064c0cc409b91c60f344ca408783b60174032c501046208d449b87be80bb017400481a50112044406e8095079a06dc1fc80ff021605842cd87390da61b4436b8661051a18fc33b839f0c1a0f1408680868067195c019405d96a20224004806504622014404880b00ba07f411a809b10190196004806501121ac435786b911a618fc467867703a202844028809101e202c148817d146a105c0bd826081430194366409b826e1efa032c00907f20224032408f8946058a044c5c3000101c62d689e30a56128c48c84130bf607b418e406d908e123c40d40658462202202ec0ff101613ec401405181422d2407f4047847a097201fc0dd05a203c2016c20b000100a625781b8804b0f5c3c240198782135a000c1db055200640e981db03ee011c0008065004a003407b8029016a00b411c8389007e095c0288af5072e0e4413f843901ae0a840fd8afb01ae09745b58191066e136a028c3b3071214a429381030812099c1d6403f87660e242e7802903ee12bc2bc8bcd00ba040c45f8b1c805b011c0ed81d300ca000400c8025005202d4006821901e207dc06b811100a200b424084af04ae00fc00440618566147c0b782e6807f10e407b81fb021600fc5328472807f0fe421c8061009201b436286d304ee0ad40e8803e80db07ec21c85f680c32ad443c82f0805b07dc016855e80a3003408880f70a2214a429380d50232097405182d704be00241e883f9033d00b600680f703ee035c1b6802d00a20e34030825d01aa1444384406183ee028c38485290a9a3062016c36d178e153426b402983ee128c014823f06921d740ee402584320064023800100ca074c0ed801d004a00a4088802d052a03dc030851107de0022030c1db03a601940008025005a018425181f70abe28a403689d900d101b625181f701d6028c4b4800b05ae070c0ba806c80c304640304043835a05da016c1db03a6019400080250052011c10c825d008612dc05e802c8087044406b85c501ee28f4004402d8432011c12e82ad03b6074c0328001004a00a408884a303be00640fb80d703f612dc5e382e10a222b8c2bd8009024e0fe41674029894607dc09182390b9e0e244ae805d035a040c20480ac804b0864023801901ae0014012825d01aa011c000806503a6076c07b80290246023c07383888053076c02380f70b8a09740e981f70002019401682e105b20464014402d808e04440ef80b50432001400e810b04be002422083f913261b44318868f040e226405c807c805317141698b150592164c2ca81d6804b011c0ed81d303ee009433780f6804b08640238005016a076c00e81df003203c406b800100ca02ac1658029012a00b40128110805b11040fd873507de110415a87910b32087c159819902fe1934308802d0afe1b1c34984cf11ea1e44339868515e624241898301083e1bc40218332805b0f7c06e40298882121401486850da2022200cc1d303b607dc032818b09760064016817100d501860d684a302ed011e1178047045601c43f481d300c2097c03281db03ee25043ef83df031609ac04d809304ad026e03081d300020302038c1d30456076c032804704be01c2047c5c716fa164c0f8869c80c308ac3f1804704be000403281d303b607dc03084810912120c1358257006a) (q (ReplayFast.packedGroup 6 0x116c0004087827a000203dc11f000101be588800080d31514000405f931a0002016c02d029501761438000809f09f4000404982b60002020c14f0001000e00b804100ee01ec02780410026000c00480190ae2024c024404f8082004c00c8009000601b402440418082050400c8b48808300645a4807b001202ac020804f0e3e216c4138837091e021a027c019012602ac2b686af119e013c02e83d7012101762518019100a0a9c044859880830104004805d00d20064036405d80d2013e00c80ab0ada1ac448788c7062a2bfa020c00901560104027885b10a2209c1e8848f012220da027c0410032024c02080090212006406d80ab002e012402e809109c2013c02f404180120064037810901560244020407b803202c202ec017049615b4358890f11ea08c402e405f981e15b4358890f118e1abc46786b70d1223d4402882d102e20ac1aa882f133a2ad41ee810f039e0b54120805e80df04dc036c2310136202a020c01915fd00ae575848301bd0066000801903aa005a011c8d311ea049a00cc0190186000400b8019008209f4055813b092201ec03740198002005c13e802b0472006406280c909f61ac446980f68033000400b827d047200bc0158443015601bc0a2806d181e002400c80030752008c09f86be8033000400b827d022e006409f84e10d7e2aca037c56d0d62178c037407b8246173c5a782db0572051a037c8d3059600244a9808700f620da02ec02d00060ea414f845d15d62d9c0698b39087602f41788268805f00040fb827d057616ec16c4017805e01d40178b490002005c0ad802f001212bc49b80b1115621d4270821d05d2097c02e83d700de161202ec02f15fd005e0178b49005e02fc04980b1002e004c02e40bf802e004c09b802f001202c4001829d13e208c401282010fd90176017805c817720bc241882c8123275c00a80868093050c2b6402f8552005e00b802f16a20244024409384620542048c001169201d403484a30162024c34b81530da22cc4044c511011101a600084a3023e01a436080c68093005c5a882a3005e000405d8b4901621a5c04885110a46000c02440bb826e2d22024c599127a1b4c0a28946804702fc42d4017800202ec38a8b25004600ec06180170b9e048c1d98048802f00040178017092e14f200bc00101760474061871500462c9416584910ada005c00440c3846a030a05dc0bb005d02fe434882717621ca205dc06b000205cc3f2407b862a0394415402f805e020c03d40b18462035a041c00115aa2d2202ec153129d00be017805d00e308dc06a405d800200bc05f80cf0276032411a80c3025a0314244805c807b00041478b8316fe2c540f2820e805f000401785cf007a1c5459280230766048c01d80498162029c0a381ef05c20b7c12f828f054203440a6403d800200bc0968009007a2c8c4bc83d70092303c4eb8015046e04e2024c3d703ee173c1cc8067020611f4092851100e224f41fb82a101c22dc201ec0010766048c1c48239007a0414164828f072e12640a6403d8002060c11c40178bc6005c07282490dd500be00082cb005e1c540558023017615b4592811d002e0022017c001005e04b404180ab00460024607856d0d62243c47a88c7021a021c01e8a0f0091020e10b8b230d621adc3578689119e020c066c2370f59020e11b82b111ea29343d886e70f5e1e44122403d805a243c46388f511a6218c42d80f5176220dc21c80bd07160e945ba803c809304c4415402f800200b416587f90de620043fa8227025a0c8c3fb87ef020210e44c3804900c21ac435786b90106243c46988f5119e19dc09a82b50fe2039c01784bf02fe0332021c04301d105561ed8ad682a7000c48788f50b0214240a982651006202c402843b0ba9054e3fb843b005d0546401848f10150516575848f16cd04d6001845d0752160406987fb0fee10ec22a813482130f5c08440198a460062079c15d0001031e0008399077a14ec01a815706520d64063406980020e6425083bd006a22ec0798069035a2a5c005407980ce01e45bf40e9894203a20a1c8f70229050656a80008277008c0004139810e1ea209ac02d0fee02f4134412982460ecc05840bb8176207c24a87ca815b12b408180ac81cb00b40724127805a2a0c1098a8080a70504213805303d1049627080030a52158208ec2350f8d0466016885b108e03961e880e4822b27d4559882a821b09bc546410987a220aa074c399075e0c2c09b8aae80e30e4c2cb405b8206016c0388027006d01c607483af095a0e642e7832705f20c1c07c800b03de01c2083c5cf16e6048c5a788be80b703a41d785cf00b607dc03380f902420dcc03841038236173c1cc8409171504063fc84890fdd03a61d783990b9e2a642168121117e22a40f7813a8177122c24487c0815b13cc056408f803a00140b0893c80e701cc29380e8809f148c53684d701760db40474007800e013a07cc00707e90206003808081ef001c1b140f5800e1c42075c007033d039e00381ca81bf001c59540db800e03e206cc00701ed035e003881281ab001c3db40cf800e2182064c0071049031e003850e818b001c42c40c3800e1f4205fc0070ffd02662778098817b13bc2c081af08ad02b62e785290ab615741c880ac8177156c1b684d68167128c27080030a462572057c5cf16ee) (ReplayFast.packedGroup 6 0x4c0db800901ba04a401180a702ca14dc593847e802b000c00e8013036e03740048001022200bc53580f0801f000c00880dd0222003608a891f1469001e0ca839c800b069412e805914ca065a000c0030022000400385b9000a03fc05a801301fa110400e81b504ba09942c081bb0d7d001e0028051000600440008009002603f400e8111000e0454362866101ba00341e88049073a2a04174808b0052140c037400d8006004400a800f0002004c00e80b5012a044400280dd0852002407e83d10afe1b1c34980450d8a265c33f86bf01fe00341fd80170256121c4dd8bcb01060fca007c003002200540008013003a02d404a8111000a0374214800907a215fc36486770d8a198407f80fd0882032c089800f051a00ca00bc01100060004009801d016a0254088800501ba10a407884bb001203f400381b5076e00d4035804105fa063c044854f1122292a006c011002a1104012820504060f442bf86c70d26011436486770d7e18d436289970d3e05f419881bf0c8a0944182851702de11c2003c003002202d41e8857f0d7e11040dd40058552000600180110002002406e83d7036e023c00b8001800600440db8009001a007400283ef022202d407e8441000e024c09580dd07ae000402d80f1091a266c4f282030d0a234c47a868f0b0a134426781ab065a0cc41578a80801b001c000809301da021c03540018006001c12e800101fe007c00640018006004400a800904ba06dc05a800101fa0074002844100b206ec02385f70d7e100c348815500f900060018007012604ac004825d036e02d400d8021015a016401d816b0292000c00885cf01ba0f5c09183b3000200ac1fb843116c60e5c07c40218006004400a84bf01ba0f5c22481b702220fe41f780210b2e03ac0d980f10dae09bc18b8677079d006e0018007012604ac00480dd04ba06dc05a801b015a00ec013402b8022005415685cf024604a405280a70446051c314862b03de199c170825f0265009e001816b0292008e00885cf024604a405280a70446051c31481ef11ea0d9c170401b802a004400180b5036e147c28e8007012604ac165800901ba0f5c12e811107f20394315816b0036088c1e4823306f203ba010c0030022005408882cb01ba0f5c2568a4705d200ac1ce401f817e01fa00bc007017e0142003c00700ea001c0288011002a000c00f80ab002e001c07f80b5036e060406e8161001200842018401004e008c18a80fd0da22a22013c0030022037404a843901e206542428061031a066430c8027166a2aca013c015002213bc04c83e904ea1b14071867f040600b4457402387660e6425d803500f60ca436088c300c9008600a801100060374055808d1271007e00180110222001c07f81b702c2037404083df003a001449e40178006004406e800701fe097413280b5012a10e402c80e3001100360018011036e007400288ea800f0044001800901ba0f5c05a809500ae009c01e81b7000e003400e803e801b000c0088015032a03c406e83d7016a02540958487082a10e400580cb007e005c506839d09da081402986628017013c05780230b9e2d8c1c8800c800f000c008801501ba02d404a812b090e013c12584390732040c08383af006e001c07e801d000a27944cd86850406243c34786cf07e6134417482ed06420084183861f003e002a003c3af02060e6402785cf004602bc04e800b086a001c183812100aa0d5c479403d8022000c02785cf016a01cc5bf8a2712a2007409080a301ba0f5c01e803f800600fa01ec4050b9e11f45b8826d00d1009e001803d0256097402b80b5012a10e40db805902d6199c31482330446032c0528027007604a2029c64700a500f6001800900ae02d4008800301ba0f5c2e78095036e016402e83f7002e019c23e8b7106b600f200bc003002e037202ec0030022005404a843900b217dc33583d704ba011c1e285110a3a147c05b80b900ce0664078809913f5015e0088015000600241658095036e044402b824b009e0374031865d0d7e1a0c55a84ef024d015e0018009022206dc1fc8056805f000c0088015012a28d4015c66101c9005e50980f0802b000c085401181b2000e038809b0056004400a8481009222ac00b80c10a0601bc001809f00ba02fc079802f159a2c02017c137002100ae0088003002e00ac3208074805702c40178237005500be00b80110886013c001807900120f5c01783a90d7e2c8c03180cc805f29ac008402b802a000c3d7848f0f4d0046058805f00da00544e88017005e004400a89d1002e013c60780030056173c0818951014602a40e0402b802a030c05d800300560ea447b82168023000c0618017002a274403980bb00560b2c00482170d62178c46988f500220e7408a84530231030e00a80c50906033a036c06d0029017e00b800300be1c52048c09100d501ce2e78023009e01ca00ac01500e3000c0384015802a026e0018714802b0054058407391be07dc00681210d8201ca00ac01708860054160800880470adc0d0809a802b005c22182cb00120f5c00b824b0ada23e44eb86b1036600541a280228163000c50a408384120632032c9e100d50066058806a8007006404180028003019400040298052000205fc933000102f607d800081630a94000409b94de0002049c12d000102465df80008113))) (q (ReplayFast.packedGroup 3 0x2c07f8081003a02540888ad1036e003c07885710001002e000800d00960044001809501ba00241eb8001001a010c0ca839d0cc6179400a80f10cc21b142c2825f002e04ac09780fd0292000402180170076173c4a081230252002c0f782db014e0b2200bc5cf0002128c0fb823911be00e408d80bd035a158a006c01100060054004809501ba044400b800d01e1005e00880030222005406e800907ae02540008a6b055203f40d281b7133e00941fc83ef0d7e0814101879f0a3614644678331056a069a00ac003002200041658015016604ac0a480110006007400082cb002a02cc29184e1006209742e780a10076) (q (ReplayFast.packedGroup 2 0x1e0018001000a125c07984e1003a025c2918085006216c2002c0110006002c07f800d000e004c03b8004800f0044001800b02c206dc06e800907ae0004007857f127a1b14288871b0cc2001a007c0110006000400580ff01ba00241eb84e1003a148c5358195073a198436289050099003600880030012) (ReplayFast.packedGroup 1 0x60004002849700860242001c0030022037408883df0002001400386830d8a19841ce82e90031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457864 : (runProg 6 (evenMask 217) (s2457864,get4 s2457864 0) p2457864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h28 h44 h56 h58 h59 h61 h64 h91 h105 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2457864 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4089,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 (R u27 Z1229 27) 57),Z2396,Z3388⟩,⟨(R u71 (R u70 Z344 70) 71),Z1510,Z2647,Z3780⟩,⟨(R u71 Z727 71),Z1749,(R u120 Z2790 120),(R Z3918 u106 106)⟩,⟨Z951,Z2005,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4108,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u27 Z1333 27),Z2462,Z3524⟩,⟨(R (R Z471 u73 73) u106 106),Z1534,(R u120 Z2679 120),Z3833⟩,⟨Z781,Z1847,(R Z2829 u56 56),Z3938⟩,⟨Z1045,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3247,Z4016⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4137 u109 109),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u28 Z1391 28),(R u57 Z2499 57),Z3633⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1575,Z2701,Z3874⟩,⟨Z849,(R u6 Z1921 6),Z2850,(R Z3958 u106 106)⟩,⟨(R u70 Z1099 70),Z2269,Z3303,Z4036⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4156,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1483,(R (R Z2589 u113 113) u122 122),Z3710⟩,⟨(R u70 Z674 70),(R Z1639 u92 92),Z2753,Z3898⟩,⟨Z894,(R u7 Z1967 7),(R u120 Z2909 120),Z3978⟩,⟨(R u71 Z1153 71),Z2342,Z3331,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1235 57),(R u107 Z2415 107),Z3441⟩,⟨(R u1 Z385 1),Z1514,Z2655,Z3789⟩,⟨Z739,Z1778,(R u120 Z2794 120),Z3924⟩,⟨Z1000,(R Z2034 u56 56),Z3204,Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4114 u106 106) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 (R u27 Z1378 27) 28),Z2473,Z3574⟩,⟨(R (R Z521 u73 73) u91 91),Z1543,Z2683,Z3840⟩,⟨Z789,Z1851,(R u120 Z2836 120),Z3944⟩,⟨(R Z1054 u69 69),(R u107 (R u105 Z2198 105) 107),(R Z3261 u125 125),(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4141,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u28 Z1395 28),Z2541,Z3658⟩,⟨(R u6 Z641 6),(R Z1586 u91 91),Z2707,Z3878⟩,⟨Z863,(R u70 Z1935 70),(R u120 Z2888 120),Z3964⟩,⟨Z1110,(R (R Z2302 u41 41) u61 61),(R u120 Z3307 120),Z4041⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4161,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1487,Z2594,Z3735⟩,⟨Z682,Z1693,Z2761,Z3904⟩,⟨Z905,(R u7 Z1974 7),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3982⟩,⟨Z1164,Z2348,Z3341,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4099,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u28 Z1280 28),(R u107 Z2427 107),Z3469⟩,⟨Z431,Z1519,Z2662,Z3805⟩,⟨Z755,Z1799,Z2806,Z3928⟩,⟨Z1004,(R u120 Z2045 120),(R (R Z3209 u122 122) u125 125),Z4006⟩⟩,⟨⟨⟨Z161,(R Z4118 u106 106),Z161,Z161⟩,(R u28 (R u27 Z1382 27) 28),Z2484,Z3591⟩,⟨(R Z578 u92 92),Z1550,Z2687,Z3859⟩,⟨(R u1 Z802 1),Z1869,(R u120 Z2840 120),Z3948⟩,⟨(R u6 Z1076 6),(R u107 Z2255 107),Z3294,Z4026⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4146,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1453 u61 61),Z2551,Z3670⟩,⟨(R u6 Z651 6),Z1615,(R Z2722 u61 61),Z3882⟩,⟨Z875,(R u70 Z1944 70),(R u120 Z2896 120),Z3968⟩,⟨(R u7 Z1130 7),Z2332,Z3313,Z4046⟩⟩,⟨⟨(R u71 Z312 71),Z1494,(R Z2620 u59 59),Z3758⟩,⟨(R u7 Z694 7),Z1705,(R Z2776 u56 56),Z3908⟩,⟨Z925,(R u71 Z1993 71),(R (R Z3099 u122 122) u123 123),Z3988⟩,⟨Z1200,(R (R Z2377 u106 106) u109 109),Z3375,(R Z4079 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4104 u109 109),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3491⟩,⟨Z442,Z1525,Z2675,Z3817⟩,⟨Z771,Z1826,Z2820,Z3934⟩,⟨Z1022,(R u120 Z2054 120),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4012⟩⟩,⟨⟨⟨Z189,(R Z4132 u109 109),Z189,Z189⟩,(R u28 Z1386 28),(R u57 Z2490 57),Z3602⟩,⟨Z596,Z1563,(R u120 Z2691 120),Z3863⟩,⟨(R u65 Z824 65),Z1905,Z2845,Z3954⟩,⟨(R u70 Z1089 70),(R u107 Z2259 107),(R u120 Z3298 120),Z4031⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4151,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2565 u58 58),Z3692⟩,⟨(R u70 Z667 70),(R Z1635 u92 92),(R (R Z2748 u113 113) u125 125),Z3886⟩,⟨Z884,(R u70 Z1950 70),(R u120 Z2900 120),Z3974⟩,⟨(R u71 Z1146 71),Z2336,Z3320,Z4051⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1500,(R Z2643 u113 113),Z3763⟩,⟨(R u71 Z717 71),Z1731,(R u120 Z2783 120),Z3914⟩,⟨(R Z945 u91 91),(R u71 Z2000 71),(R (R Z3104 u92 92) u122 122),Z3992⟩,⟨Z1210,Z2385,Z3382,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4090,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 (R u27 Z1231 27) 57),Z2398,Z3390⟩,⟨(R u71 (R u70 Z345 70) 71),Z1511,Z2649,Z3784⟩,⟨(R u71 Z729 71),Z1752,(R u120 Z2791 120),(R Z3921 u109 109)⟩,⟨Z978,Z2011,(R (R (R Z3181 u58 58) u61 61) u64 64),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4110,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u27 Z1348 27) u59 59),Z2464,Z3534⟩,⟨(R (R Z472 u73 73) u106 106),(R u27 Z1535 27),(R u120 Z2680 120),Z3835⟩,⟨Z784,Z1848,(R u120 Z2833 120),Z3941⟩,⟨Z1048,(R (R Z2142 u41 41) u58 58),(R (R Z3258 u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4138 u109 109),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u28 Z1392 28),(R u57 Z2503 57),Z3641⟩,⟨Z633,Z1576,Z2703,Z3875⟩,⟨Z856,(R u6 Z1923 6),Z2858,(R Z3961 u109 109)⟩,⟨(R u70 Z1100 70),(R (R Z2297 u41 41) u61 61),(R u120 Z3304 120),(R Z4037 u106 106)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4157,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1484,(R (R Z2591 u113 113) u122 122),Z3712⟩,⟨(R u70 Z676 70),(R u1 Z1644 1),Z2758,Z3901⟩,⟨Z896,(R u7 Z1968 7),(R u120 Z2910 120),Z3979⟩,⟨(R u71 Z1155 71),Z2343,Z3333,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4095,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1269,Z2416,Z3443⟩,⟨Z421,Z1516,Z2656,Z3791⟩,⟨Z746,(R u107 Z1780 107),Z2796,Z3925⟩,⟨(R Z1001 u92 92),(R Z2035 u56 56),(R (R Z3205 u122 122) u125 125),Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4115 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 (R u27 Z1379 27) 28),Z2479,Z3575⟩,⟨Z527,Z1544,(R u120 Z2684 120),Z3841⟩,⟨Z792,Z1852,(R u120 Z2837 120),Z3945⟩,⟨(R u6 Z1065 6),(R u107 Z2201 107),(R (R Z3263 u123 123) u125 125),(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4142,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1428,Z2544,Z3661⟩,⟨(R u6 Z642 6),Z1587,Z2712,Z3879⟩,⟨Z866,(R u70 Z1938 70),(R u120 Z2891 120),Z3965⟩,⟨(R u7 Z1124 7),Z2329,(R u120 Z3308 120),Z4042⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4165,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1488,(R Z2615 u59 59),Z3737⟩,⟨Z686,Z1695,Z2762,Z3905⟩,⟨(R u27 Z907 27),(R u7 Z1976 7),Z3052,Z3983⟩,⟨Z1194,Z2369,Z3353,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4100,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1294 u58 58),(R Z2432 u109 109),Z3470⟩,⟨Z434,Z1520,Z2663,Z3806⟩,⟨Z758,Z1805,Z2817,Z3929⟩,⟨Z1008,Z2048,(R Z3210 u122 122),Z4009⟩⟩,⟨⟨⟨Z162,(R Z4120 u106 106),Z162,Z162⟩,(R u28 (R u27 Z1383 27) 28),Z2485,Z3593⟩,⟨(R Z579 u92 92),(R u27 Z1552 27),Z2688,Z3860⟩,⟨(R u1 Z811 1),(R Z1874 u5 5),(R u120 Z2841 120),Z3951⟩,⟨(R u6 Z1077 6),(R u107 Z2256 107),(R u120 Z3295 120),Z4027⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4147,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1454 u61 61),Z2553,Z3689⟩,⟨(R u6 Z653 6),Z1616,Z2729,Z3883⟩,⟨Z876,(R u70 Z1946 70),(R u120 Z2897 120),Z3969⟩,⟨(R u71 Z1139 71),Z2333,Z3317,Z4047⟩⟩,⟨⟨(R u71 Z313 71),Z1496,Z2639,Z3759⟩,⟨(R u7 Z695 7),Z1707,(R u120 Z2780 120),Z3911⟩,⟨Z928,(R u71 Z1994 71),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3989⟩,⟨(R u120 Z1202 120),(R (R Z2378 u106 106) u109 109),Z3376,(R Z4081 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4105,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1320 u89 89) u122 122),(R Z2459 u64 64),Z3517⟩,⟨Z443,Z1526,Z2676,Z3823⟩,⟨Z775,Z1827,Z2821,Z3935⟩,⟨(R Z1025 u5 5),Z2059,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4013⟩⟩,⟨⟨⟨Z190,(R Z4133 u109 109),Z190,Z190⟩,(R u28 Z1387 28),(R u57 Z2493 57),Z3603⟩,⟨Z599,Z1564,(R u120 Z2692 120),Z3866⟩,⟨(R u65 Z830 65),(R u6 Z1909 6),Z2846,Z3955⟩,⟨(R u70 Z1091 70),Z2266,(R u120 Z3299 120),Z4032⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4152,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1479 u89 89) u125 125),(R Z2566 u58 58),Z3696⟩,⟨(R u70 Z668 70),(R Z1636 u92 92),(R Z2750 u125 125),Z3895⟩,⟨Z886,(R u70 Z1951 70),(R u120 Z2906 120),Z3975⟩,⟨(R u71 Z1148 71),Z2339,Z3321,(R Z4052 u106 106)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1502,(R (R Z2644 u113 113) u123 123),Z3775⟩,⟨(R u71 Z720 71),(R (R Z1741 u97 97) u106 106),Z2784,Z3915⟩,⟨(R Z948 u91 91),(R u71 Z2002 71),Z3158,(R Z3993 u106 106)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2386,Z3384,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4091 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 (R u27 Z1232 27) 57),(R u107 Z2413 107),Z3415⟩,⟨(R u1 Z373 1),Z1512,Z2650,Z3786⟩,⟨(R u71 Z732 71),(R Z1768 u43 43),(R u120 Z2792 120),(R Z3922 u109 109)⟩,⟨(R Z998 u92 92),Z2016,(R (R Z3183 u58 58) u61 61),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4111,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 (R u27 Z1376 27) 28),Z2470,Z3564⟩,⟨Z474,Z1538,Z2681,Z3837⟩,⟨Z786,Z1849,(R u120 Z2834 120),Z3942⟩,⟨(R Z1051 u69 69),(R (R Z2143 u44 44) u58 58),(R (R Z3259 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4139 u109 109),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u28 Z1393 28),(R u57 Z2505 57),Z3644⟩,⟨(R u6 Z635 6),(R Z1581 u91 91),Z2704,Z3876⟩,⟨Z858,(R u6 Z1924 6),(R u120 Z2886 120),(R Z3962 u109 109)⟩,⟨(R u70 Z1102 70),(R (R Z2299 u41 41) u61 61),(R u120 Z3305 120),(R Z4039 u109 109)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4159,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1485,(R (R Z2592 u113 113) u122 122),Z3713⟩,⟨(R u70 Z677 70),(R u1 Z1647 1),Z2759,Z3902⟩,⟨Z898,(R u7 Z1971 7),(R u120 Z2911 120),Z3980⟩,⟨(R u71 Z1156 71),Z2345,Z3335,Z4058⟩⟩⟩,⟨⟨⟨⟨Z35,Z4096,Z35,Z35⟩,(R u28 Z1272 28),Z2418,Z3445⟩,⟨Z424,Z1517,Z2657,Z3792⟩,⟨Z749,(R u107 Z1789 107),Z2797,Z3926⟩,⟨(R Z1002 u92 92),(R u120 Z2040 120),(R (R Z3206 u122 122) u125 125),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4116 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 (R u27 Z1380 27) 28),Z2482,Z3579⟩,⟨(R Z576 u92 92),(R u27 Z1547 27),(R u120 Z2685 120),Z3854⟩,⟨(R u1 Z795 1),Z1860,(R u120 Z2838 120),Z3946⟩,⟨(R u6 Z1067 6),(R (R u107 Z2221 107) u123 123),(R u120 Z3292 120),Z4024⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4144,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1450 u61 61),Z2547,Z3663⟩,⟨(R u6 Z647 6),Z1590,Z2713,Z3880⟩,⟨Z868,(R u70 Z1940 70),(R u120 Z2893 120),Z3966⟩,⟨(R u7 Z1126 7),Z2330,Z3309,Z4043⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4166,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1490,(R Z2616 u59 59),Z3739⟩,⟨(R u7 Z688 7),Z1701,Z2770,Z3906⟩,⟨(R u27 Z913 27),(R u71 Z1988 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3984⟩,⟨(R u120 Z1196 120),Z2371,Z3372,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4101,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2435,Z3472⟩,⟨Z437,Z1522,Z2667,Z3810⟩,⟨Z760,(R Z1823 u44 44),Z2818,Z3930⟩,⟨Z1013,(R u120 Z2049 120),Z3211,Z4010⟩⟩,⟨⟨⟨Z187,(R Z4121 u106 106),Z187,Z187⟩,(R u28 (R u27 Z1384 27) 28),Z2486,Z3596⟩,⟨Z580,(R u27 Z1553 27),Z2689,Z3861⟩,⟨Z814,(R Z1875 u5 5),Z2843,Z3952⟩,⟨Z1079,(R u107 Z2257 107),Z3296,Z4029⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4148,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1456,(R Z2562 u58 58),Z3690⟩,⟨(R u70 Z661 70),Z1628,Z2736,Z3884⟩,⟨Z880,(R u70 Z1947 70),(R u120 Z2898 120),Z3970⟩,⟨(R u71 Z1142 71),Z2334,Z3318,Z4049⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1497,(R (R Z2641 u113 113) u123 123),Z3760⟩,⟨(R u7 Z700 7),Z1710,(R u120 Z2781 120),Z3912⟩,⟨Z931,(R u71 Z1997 71),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3990⟩,⟨(R u120 Z1204 120),(R (R Z2380 u106 106) u109 109),Z3378,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4106,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3519⟩,⟨Z459,Z1528,Z2677,Z3824⟩,⟨Z777,Z1831,Z2823,Z3936⟩,⟨(R Z1027 u5 5),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3235 u61 61) u64 64),Z4014⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4134 u109 109),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u28 Z1389 28),(R u57 Z2496 57),Z3613⟩,⟨(R Z601 u5 5),Z1569,Z2693,Z3868⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1915 6),Z2847,Z3956⟩,⟨(R u70 Z1095 70),Z2267,Z3300,Z4034⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4153,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1480 u89 89) u125 125),(R Z2567 u58 58),Z3707⟩,⟨(R u70 Z670 70),Z1637,(R (R Z2751 u113 113) u125 125),Z3896⟩,⟨Z889,(R u7 Z1962 7),(R u120 Z2907 120),Z3976⟩,⟨(R u71 Z1150 71),Z2340,Z3327,(R Z4054 u109 109)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1508,(R Z2645 u123 123),Z3776⟩,⟨(R u71 Z721 71),(R (R Z1744 u97 97) u106 106),Z2787,Z3916⟩,⟨(R Z949 u91 91),(R u71 Z2003 71),Z3178,(R Z3994 u106 106)⟩,⟨(R u57 Z1223 57),Z2390,Z3385,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4093 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1234 57),(R u107 Z2414 107),Z3417⟩,⟨(R u1 Z376 1),Z1513,Z2651,Z3787⟩,⟨Z735,(R u107 Z1777 107),(R u120 Z2793 120),Z3923⟩,⟨(R Z999 u92 92),Z2022,(R (R Z3184 u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 (R u27 Z1377 27) 28),Z2471,Z3572⟩,⟨(R u107 Z507 107),(R u27 Z1541 27),Z2682,Z3839⟩,⟨Z787,Z1850,(R u120 Z2835 120),Z3943⟩,⟨(R Z1053 u69 69),(R u107 (R u105 Z2197 105) 107),(R (R Z3260 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4140,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u28 Z1394 28),(R u57 Z2506 57),Z3656⟩,⟨(R u6 Z638 6),(R Z1585 u91 91),Z2706,Z3877⟩,⟨Z860,(R u6 Z1925 6),(R u120 Z2887 120),Z3963⟩,⟨(R u70 Z1103 70),(R (R Z2301 u41 41) u61 61),Z3306,Z4040⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4160,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1486,(R Z2593 u122 122),Z3733⟩,⟨(R u70 Z679 70),(R u1 Z1659 1),Z2760,Z3903⟩,⟨(R u27 Z900 27),(R u7 Z1973 7),(R u57 Z2927 57),Z3981⟩,⟨Z1158,Z2346,Z3337,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4097,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1275,(R u107 Z2425 107),Z3446⟩,⟨Z425,Z1518,Z2661,Z3803⟩,⟨Z752,(R Z1795 u97 97),Z2804,Z3927⟩,⟨(R Z1003 u92 92),(R u120 Z2043 120),(R (R Z3207 u122 122) u125 125),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4117 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 (R u27 Z1381 27) 28),Z2483,Z3589⟩,⟨(R Z577 u92 92),Z1549,(R u120 Z2686 120),Z3858⟩,⟨(R u1 Z800 1),Z1866,(R u120 Z2839 120),Z3947⟩,⟨(R u6 Z1074 6),(R u107 Z2254 107),Z3293,Z4025⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4145,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1451 u61 61),Z2548,Z3665⟩,⟨(R u6 Z650 6),(R u28 Z1599 28),(R Z2721 u61 61),Z3881⟩,⟨Z873,(R u70 Z1941 70),(R u120 Z2894 120),Z3967⟩,⟨(R u7 Z1127 7),Z2331,(R u120 Z3310 120),Z4045⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4167,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1491,(R Z2618 u59 59),Z3756⟩,⟨(R u7 Z691 7),Z1704,Z2771,Z3907⟩,⟨(R u27 Z916 27),(R u71 Z1991 71),Z3095,Z3987⟩,⟨(R u120 Z1198 120),(R (R Z2376 u106 106) u109 109),Z3373,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4102 u106 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3483⟩,⟨Z440,Z1523,(R u120 Z2674 120),Z3811⟩,⟨Z769,(R Z1825 u44 44),Z2819,Z3933⟩,⟨Z1019,(R u120 Z2051 120),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4011⟩⟩,⟨⟨⟨Z188,(R Z4122 u106 106),Z188,Z188⟩,(R u28 (R u27 Z1385 27) 28),Z2487,Z3598⟩,⟨Z590,Z1562,(R u120 Z2690 120),Z3862⟩,⟨(R u65 Z821 65),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2844,Z3953⟩,⟨(R u70 Z1086 70),(R u107 Z2258 107),Z3297,Z4030⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4150,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2563 u58 58),Z3691⟩,⟨(R u70 Z664 70),(R Z1634 u92 92),(R (R Z2747 u113 113) u125 125),Z3885⟩,⟨Z882,(R u70 Z1949 70),(R u120 Z2899 120),Z3973⟩,⟨(R u71 Z1144 71),Z2335,Z3319,Z4050⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1499,(R (R Z2642 u113 113) u123 123),Z3762⟩,⟨(R u7 Z701 7),Z1716,(R u120 Z2782 120),Z3913⟩,⟨Z937,(R u71 Z1999 71),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3991⟩,⟨(R u120 Z1207 120),Z2382,Z3380,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4107,Z88,Z88⟩,(R u28 (R u27 Z1327 27) 28),(R (R Z2461 u44 44) u64 64),Z3521⟩,⟨(R (R Z469 u73 73) u106 106),Z1532,(R u120 Z2678 120),Z3830⟩,⟨Z778,Z1846,Z2824,Z3937⟩,⟨Z1043,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3237 u59 59) u61 61),Z4015⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4135 u109 109),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u28 Z1390 28),(R u57 Z2497 57),Z3620⟩,⟨(R Z602 u5 5),Z1570,Z2700,Z3873⟩,⟨Z845,(R u6 Z1918 6),Z2849,(R Z3957 u106 106)⟩,⟨(R u70 Z1097 70),Z2268,(R u120 Z3301 120),Z4035⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4155,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1481,(R (R Z2588 u113 113) u122 122),Z3708⟩,⟨(R u70 Z673 70),(R Z1638 u92 92),(R (R Z2752 u113 113) u125 125),Z3897⟩,⟨Z892,(R u7 Z1965 7),(R u120 Z2908 120),Z3977⟩,⟨(R u71 Z1152 71),Z2341,Z3328,Z4055⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1509,(R (R Z2646 u113 113) u123 123),Z3778⟩,⟨(R u71 Z726 71),Z1746,Z2788,(R Z3917 u106 106)⟩,⟨(R Z950 u91 91),(R u71 Z2004 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z3997 u109 109)⟩,⟨(R u57 Z1225 57),Z2392,Z3386,Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457864 ok2457864)
