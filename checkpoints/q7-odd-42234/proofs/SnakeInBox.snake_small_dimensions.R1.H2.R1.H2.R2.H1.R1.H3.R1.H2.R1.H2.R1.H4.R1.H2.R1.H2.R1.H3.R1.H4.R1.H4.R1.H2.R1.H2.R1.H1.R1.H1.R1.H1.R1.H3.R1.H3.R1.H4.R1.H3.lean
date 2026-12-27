import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 8560118009301034107016) (lf 16644915320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15638077637) (lf 9298240007367613317292)) (node (node (lf 270353) (lf 1106053) (lf 270353) (lf 270353)) (lf 16174686377) (lf 132505178595533) (lf 1007667)) (node (node (lf 1946378261) (lf 17046683655) (lf 1946378261) (lf 1946378261)) (lf 136901614297241) (lf 17114587295) (lf 17249050849)) (node (node (lf 29139809902627) (lf 125356405981236) (lf 29139809902627) (lf 29139809902627)) (lf 12819325103) (lf 66527500754985) (lf 3408169))) (node (node (node (lf 73735) (lf 3506533) (lf 73735) (lf 73735)) (lf 3288703013) (lf 5167996997) (lf 132507192058031)) (node (node (lf 46730922074131) (lf 737285) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608782356) (lf 14899789974) (lf 8255135803)) (node (node (lf 14832345237) (lf 15033171985) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550665754) (lf 1013431976714698912) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 138550679928886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819341497) (lf 16175145189) (lf 3522869))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 14832738501) (lf 1974385)) (node (node (lf 100615985504407) (lf 17046683653) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947542) (lf 53332555816989) (lf 1153060608667254972)) (node (node (lf 10671579287) (lf 92369177608216) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 13134550210374361710628) (lf 3244303)) (node (node (lf 96218610196643) (lf 1917012) (lf 96218610196643) (lf 96218610196643)) (lf 17248493745) (lf 130857655943338) (lf 3277119))) (node (node (node (lf 385055) (lf 3375485) (lf 385055) (lf 385055)) (lf 16040452267) (lf 14966989007) (lf 141303419363505)) (node (node (lf 720660063086346376) (lf 737287) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136281) (lf 138553297830044) (lf 1153061708313116862)) (node (node (lf 15100813465) (lf 102265856147496) (lf 15100813465) (lf 15100813465)) (lf 16980091037) (lf 13208364209916567371814) (lf 3195163)) (node (node (lf 57727112241189) (lf 131956428636256) (lf 57727112241189) (lf 57727112241189)) (lf 55531042021443) (lf 130307900350669) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 138554572243056) (lf 129205167038635) (lf 129205167038635)) (lf 127556637982856) (lf 62129856897071)) (node (node (lf 1319057) (lf 10200743941) (lf 1319057) (lf 1319057)) (lf 3557187619) (lf 15101206733) (lf 206716307046456)) (node (node (lf 4093878293) (lf 11274616849) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 6510338129) (lf 17248952545)) (node (node (lf 55528357437477) (lf 136351522422836) (lf 55528357437477) (lf 55528357437477)) (lf 12819292319) (lf 66528037642281) (lf 3162411))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 6241787981) (lf 131407411994831)) (node (node (lf 46732801155093) (lf 15301640197) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 8120967193) (lf 1711436586065690684)) (node (node (lf 6375612447) (lf 15435874321) (lf 6375612447) (lf 6375612447)) (lf 104466222637226) (lf 1153045214430625952) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 123157785346106) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819308705) (lf 15638241449) (lf 3473719))) (node (node (node (lf 1286289) (lf 3473779) (lf 1286289) (lf 1286289)) (lf 7449485359) (lf 5436465227) (lf 62129722695761)) (node (node (lf 819742003801809030) (lf 1187975) (lf 819742003801809030) (lf 819742003801809030)) (lf 105015777091751) (lf 68725718605853) (lf 1720444884832075870)) (node (node (lf 14966579351) (lf 10201235480) (lf 14966579351) (lf 14966579351)) (lf 12685107373) (lf 129757943210180) (lf 3391763)) (node (node (lf 127005875314855) (lf 17046683732) (lf 127005875314855) (lf 127005875314855)) (lf 1153025970829459616) (lf 62129722662957) (lf 3547567))) (node (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 16040714443) (lf 141303419347153)) (node (node (lf 828750302635262088) (lf 15301640199) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279021593) (lf 53332690034719) (lf 17249067261)) (node (node (lf 2885984291) (lf 125355600674856) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 131407277777063) (lf 3490079)) (node (node (lf 57728185999397) (lf 126459138850916) (lf 57728185999397) (lf 57728185999397)) (lf 15369609413) (lf 139104396091621) (lf 3211601)))) (node (node (node (node (lf 73733) (lf 3408225) (lf 73733) (lf 73733)) (node (lf 129205167022243) (lf 139654889193596) (lf 129205167022243) (lf 129205167022243)) (lf 50032947060803) (lf 69826438291503)) (node (node (lf 1812111379) (lf 12080021509) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 8855446076609906966672) (lf 16712007864)) (node (node (lf 10805813403) (lf 12214255633) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 141302345490653) (lf 3195139)) (node (node (lf 99517145063587) (lf 12214501430) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 128108608659625) (lf 3178801))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 7315628109) (lf 140203773452495)) (node (node (lf 85772108734596) (lf 1916933) (lf 85772108734596) (lf 85772108734596)) (lf 103366241058964) (lf 52233044189211) (lf 141304224653533)) (node (node (lf 4228112407) (lf 16107044881) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 6913024067) (lf 3178765)) (node (node (lf 56628003282983) (lf 131953878499386) (lf 56628003282983) (lf 56628003282983)) (lf 17248542881) (lf 16712016041) (lf 3391803))) (node (node (node (lf 1417373) (lf 3408249) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 5302214727) (lf 111225344864161882050265136)) (node (node (lf 1677893641) (lf 11275395112) (lf 1677893641) (lf 1677893641)) (lf 855785096552431766) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 10625473221738958618640) (lf 126454038577176) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665309) (lf 129757741613220) (lf 3227925)) (node (node (lf 127005875364007) (lf 1917018) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 68726792429613) (lf 3293509))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 11215841098488869093392) (lf 8781650092566125297862) (lf 132506789224625)) (node (node (lf 50031738740763) (lf 1916935) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974313) (lf 69825364451359) (lf 141304358904033)) (node (node (lf 3422871587) (lf 136350717116456) (lf 3422871587) (lf 3422871587)) (lf 69823216705583) (lf 127558852591782) (lf 3178789)) (node (node (lf 89464347826474012186542088) (lf 138553766936676) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1695943) (lf 139104396091565) (lf 3424597)))) (node (node (node (node (lf 1122437) (lf 3375461) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 13826097355) (lf 132507192090831)) (node (node (lf 3422773267) (lf 12482723845) (lf 3422773267) (lf 3422773267)) (lf 29140480991253) (lf 1531274456545656852) (lf 8389615707)) (node (node (lf 10805813397) (lf 688145) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 141302345490593) (lf 3293443)) (node (node (lf 99517413531813) (lf 126456051843126) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 16712016103) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 15906480331) (lf 8855513644349823500462)) (node (node (lf 30238650343447) (lf 16643981317) (lf 30238650343447) (lf 30238650343447)) (lf 34638441930775) (lf 12765696389844702937114) (lf 140754468831420)) (node (node (lf 10805829787) (lf 16912449553) (lf 10805829787) (lf 10805829787)) (lf 68723570860085) (lf 59930430971973) (lf 3293453)) (node (node (lf 56628540203047) (lf 737364) (lf 56628540203047) (lf 56628540203047)) (lf 12685025441) (lf 130857723322570) (lf 3277117))) (node (node (node (lf 253969) (lf 3506553) (lf 253969) (lf 253969)) (lf 12819243183) (lf 7449862223) (lf 141303419363565)) (node (node (lf 84122774184073) (lf 12214919222) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813337) (lf 105180088500219139439820828) (lf 140203773386943)) (node (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (lf 12685058221) (lf 61029942616103) (lf 3277079)) (node (node (lf 8486322024707362447494) (lf 17046683738) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644359235) (lf 139104396091627) (lf 3227975))) (node (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 12396644407632502292496) (lf 9445818464107209818288)) (node (node (lf 102815008792731) (lf 16643981319) (lf 102815008792731) (lf 102815008792731)) (lf 12416639129) (lf 15101321375) (lf 141304224751841)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 11732412989545260630046) (lf 66527500755045) (lf 3211559)) (node (node (lf 6789194545579406164104) (lf 136354877866086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15637995717) (lf 9298240007368016167084) (lf 3227993))))) (node (node (node (node (node (lf 286727) (lf 3440987) (lf 286727) (lf 286727)) (node (lf 1400875) (lf 16913350780) (lf 1400875) (lf 1400875)) (lf 127557309087940) (lf 1957999)) (node (node (lf 401425) (lf 1187845) (lf 401425) (lf 401425)) (lf 8855234388183685070992) (lf 15101206735) (lf 811059)) (node (node (lf 4093878299) (lf 17046757502) (lf 4093878299) (lf 4093878299)) (lf 12416622761) (lf 1144037465621381278) (lf 141303956250849)) (node (node (lf 55528088969251) (lf 126455917625396) (lf 55528088969251) (lf 55528088969251)) (lf 12819325087) (lf 66528037642341) (lf 3424553))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (lf 4094042157) (lf 6241755211) (lf 140203907735759)) (node (node (lf 29139004465171) (lf 1089626) (lf 29139004465171) (lf 29139004465171)) (lf 11363446580124630417428) (lf 8120967253) (lf 2072701)) (node (node (lf 14832607389) (lf 15033573472) (lf 14832607389) (lf 14832607389)) (lf 94905178115550791936065562) (lf 1153045214564941984) (lf 3482023)) (node (node (lf 8412490009117514285188) (lf 139650191573046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819341489) (lf 132506789388457) (lf 3359031))) (node (node (node (lf 630813) (lf 3359091) (lf 630813) (lf 630813)) (lf 1433647) (lf 15906480325) (lf 62129856946281)) (node (node (lf 10671562903) (lf 17046741118) (lf 10671562903) (lf 10671562903)) (lf 11437233557518980268054) (lf 51133398294605) (lf 2089087)) (node (node (lf 12819095707) (lf 98966247473176) (lf 12819095707) (lf 12819095707)) (lf 11658617006051033448476) (lf 13134568226422339960868) (lf 3260687)) (node (node (lf 100616656707747) (lf 16107044948) (lf 100616656707747) (lf 100616656707747)) (lf 17248428193) (lf 1941613) (lf 3309887))) (node (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (lf 12819226791) (lf 16040730831) (lf 132507191877809)) (node (node (lf 828750302635278484) (lf 1106010) (lf 828750302635278484) (lf 828750302635278484)) (lf 31339638497305) (lf 1826911) (lf 140203706269886)) (node (node (lf 8264866511433774596240) (lf 11274977320) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971885) (lf 13208337187768711561254) (lf 3277083)) (node (node (lf 31339370061863) (lf 136354475212896) (lf 31339370061863) (lf 31339370061863)) (lf 55531042086981) (lf 130307900350637) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 139654083887216) (lf 102816082649251) (lf 102816082649251)) (lf 127557309087880) (lf 69826572574799)) (node (node (lf 1450129) (lf 10201636888) (lf 1450129) (lf 1450129)) (lf 3557187603) (lf 16174948557) (lf 17181909224)) (node (node (lf 6241361941) (lf 11275477032) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 6510321745) (lf 9482770506747171700960)) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (lf 17114325175) (lf 132506789404901) (lf 3195179))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 7315529805) (lf 131407411994799)) (node (node (lf 46732801187861) (lf 15301910628) (lf 46732801187861) (lf 46732801187861)) (lf 103366442524836) (lf 189122443116568) (lf 1711436586065559612)) (node (node (lf 2080595991) (lf 15436226662) (lf 2080595991) (lf 2080595991)) (lf 104466222637210) (lf 6913040483) (lf 3178761)) (node (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (lf 17248542905) (lf 16712081641) (lf 3522871))) (node (node (node (lf 1679505) (lf 3539315) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 5436465223) (lf 62129722499121)) (node (node (lf 1253401) (lf 10200743943) (lf 1253401) (lf 1253401)) (lf 104465954168998) (lf 53332555767885) (lf 1720444884832075838)) (node (node (lf 14966841503) (lf 10201284632) (lf 14966841503) (lf 14966841503)) (lf 12685107357) (lf 129757943210148) (lf 3522835)) (node (node (lf 100617059360931) (lf 15033172058) (lf 100617059360931) (lf 100617059360931)) (lf 1153025970829394080) (lf 68727060930637) (lf 3178821))) (node (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 14966972615) (lf 141303419347121)) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (lf 11511308765289750364184) (lf 69825498701903) (lf 141304358969585)) (node (node (lf 3422855203) (lf 126455112319016) (lf 3422855203) (lf 3422855203)) (lf 34638576148527) (lf 130857454854342) (lf 3178785)) (node (node (lf 89462576903014139050622984) (lf 15705342052) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125358017388676) (lf 132507057823949) (lf 3342673)))) (node (node (node (node (lf 172037) (lf 3473761) (lf 172037) (lf 172037)) (lf 837765199746654370) (lf 50033081278531) (lf 13503521126143398363182)) (node (node (lf 3422724115) (lf 12080685108) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 6241820741) (lf 140754200363192)) (node (node (lf 10537361557) (lf 12215001142) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 123710025212065) (lf 3219847)) (node (node (lf 125905424130211) (lf 12214550582) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 136905372803303) (lf 3211569))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906218155) (lf 14027432139) (lf 140203773452463)) (node (node (lf 98966516703364) (lf 1917061) (lf 98966516703364) (lf 98966516703364)) (lf 846777897163456660) (lf 12765696389844770185290) (lf 141304224522429)) (node (node (lf 6375596055) (lf 16107315312) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 6913024035) (lf 3195149)) (node (node (lf 56628540153895) (lf 136351925076026) (lf 56628540153895) (lf 56628540153895)) (lf 12685090993) (lf 9150666052579048063144) (lf 3440955))) (node (node (node (lf 1679517) (lf 3424633) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 7449731147) (lf 13577312605488510795824)) (node (node (lf 2214797321) (lf 12080021511) (lf 2214797321) (lf 2214797321)) (lf 104465886920854) (lf 68725987057693) (lf 141304358887647)) (node (node (lf 10625756950164884652048) (lf 15704719384) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100906021045) (lf 1062977070777794724) (lf 3277077)) (node (node (lf 6715398561535624495238) (lf 16107044954) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033730115) (lf 13429734148748914294828) (lf 3342661))) (node (node (node (lf 1695879) (lf 3408255) (lf 1695879) (lf 1695879)) (lf 11216124826914795126800) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 50031738707987) (lf 1917063) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 12913153249393756454942) (lf 17249067249)) (node (node (lf 6644097059) (lf 138549740404776) (lf 6644097059) (lf 6644097059)) (lf 69823216705567) (lf 130857387475110) (lf 3195173)) (node (node (lf 89464347826477860678582280) (lf 139653278580836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15503843527) (lf 139104127590605) (lf 3473749)))) (node (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 15705145547) (lf 132507192090799)) (node (node (lf 10109040946669330530323) (lf 12483338298) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 33538930286629) (lf 1827015) (lf 8389615675)) (node (node (lf 12684894365) (lf 1187924) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 141302345474257) (lf 3326211)) (node (node (lf 125905692598437) (lf 15704965174) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 136904835915945) (lf 3391797))) (node (node (node (lf 237585) (lf 3408241) (lf 237585) (lf 237585)) (lf 12684992677) (lf 14027432133) (lf 9372026984762365821102)) (node (node (lf 10256524826167014998022) (lf 16644087928) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 34638307680295) (lf 1810525) (lf 140754468700348)) (node (node (lf 10805829783) (lf 16912621692) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 59930162274341) (lf 3326221)) (node (node (lf 88858040197222780681601030) (lf 15033172052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17248526513) (lf 130857723322538) (lf 3309885))) (node (node (node (lf 385041) (lf 3539321) (lf 385041) (lf 385041)) (lf 16040468655) (lf 100949364644900102929465414) (lf 132507192107217)) (node (node (lf 88520954929289) (lf 12482723847) (lf 88520954929289) (lf 88520954929289)) (lf 66524279136309) (lf 139103322218701) (lf 140754603065566)) (node (node (lf 15100813471) (lf 139648178307096) (lf 15100813471) (lf 15100813471)) (lf 12685058205) (lf 61029808365607) (lf 3424537)) (node (node (lf 8486322024707295297670) (lf 125359358771296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644392003) (lf 132507057873101) (lf 3342663))) (node (node (node (lf 927837191354318982) (lf 3539327) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686383) (lf 12396716465226540220432) (lf 9445818464106941382832)) (node (node (lf 10604478619) (lf 16644104312) (lf 10604478619) (lf 10604478619)) (lf 16711622839) (lf 140202833862863) (lf 17249050873)) (node (node (lf 11476983971) (lf 12080283700) (lf 11476983971) (lf 11476983971)) (lf 11732696719070832541742) (lf 57731273498665) (lf 3227943)) (node (node (lf 8560118009301034123428) (lf 138553901154406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15638077639) (lf 8855504637150434525356) (lf 3277145))))) (node (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (node (lf 32438613270563) (lf 17047568510) (lf 32438613270563) (lf 32438613270563)) (lf 114362498449544) (lf 69826572574823)) (node (node (lf 663569) (lf 1089553) (lf 663569) (lf 663569)) (lf 3691421747) (lf 16174948559) (lf 203417839222834)) (node (node (lf 6241361947) (lf 10200743953) (lf 6241361947) (lf 6241361947)) (lf 12416622745) (lf 1843297) (lf 17249018097)) (node (node (lf 55528894275619) (lf 15704948788) (lf 55528894275619) (lf 55528894275619)) (lf 17114325179) (lf 62129454227497) (lf 3457321))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (lf 7315267629) (lf 7315497035) (lf 140203907735727)) (node (node (lf 46732801122323) (lf 15033171973) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 6510256153) (lf 68726792364093)) (node (node (lf 2214846487) (lf 15301640209) (lf 2214846487) (lf 2214846487)) (lf 94905178124557991190806554) (lf 9445746397716005126304) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 12482936890) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819341473) (lf 16712016101) (lf 3408183))) (node (node (node (lf 630829) (lf 3391859) (lf 630829) (lf 630829)) (lf 3288719399) (lf 15906611405) (lf 62129856946225)) (node (node (lf 12282175639) (lf 139271) (lf 12282175639) (lf 12282175639)) (lf 11437260579666835849238) (lf 68725718605909) (lf 69827243532351)) (node (node (lf 14966579355) (lf 100065759117336) (lf 14966579355) (lf 14966579355)) (lf 11658900734477227884572) (lf 128108474179749) (lf 3293455)) (node (node (lf 127004935774371) (lf 16643981396) (lf 127004935774371) (lf 127004935774371)) (lf 855787295642878112) (lf 68727060930661) (lf 3326271))) (node (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (lf 16040452263) (lf 13893198023) (lf 141303419347177)) (node (node (lf 828746454143238280) (lf 15033171975) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279119913) (lf 53332690034767) (lf 141304359002361)) (node (node (lf 1335331) (lf 11275026472) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 13208364209916567142438) (lf 3440925)) (node (node (lf 31339370061861) (lf 138553498501216) (lf 31339370061861) (lf 31339370061861)) (lf 11953868503918561476612) (lf 139104127639757) (lf 3457359)))) (node (node (node (node (lf 10872733828) (lf 3342687) (lf 10872733828) (lf 10872733828)) (node (lf 129204361715875) (lf 138555109113976) (lf 129204361715875) (lf 129204361715875)) (lf 127557309071496) (lf 69826572574767)) (node (node (lf 1712273) (lf 11274616837) (lf 1712273) (lf 1712273)) (lf 3959873587) (lf 132506252353741) (lf 140754200363192)) (node (node (lf 6241624093) (lf 12080021521) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 12986944728738600452128) (lf 3162371)) (node (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (lf 17114325167) (lf 136904835916005) (lf 3244331))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 6241755205) (lf 140203773485263)) (node (node (lf 83418980732527781374738436) (lf 15435874309) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366442524820) (lf 189124053729304) (lf 14020088513050138345532)) (node (node (lf 4228112411) (lf 1916945) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 6778806339) (lf 3211529)) (node (node (lf 56627600613411) (lf 126456320278586) (lf 56627600613411) (lf 56627600613411)) (lf 12819243169) (lf 136905372803241) (lf 3178809))) (node (node (node (lf 1286277) (lf 3252619) (lf 1286277) (lf 1286277)) (lf 7449468971) (lf 6376005711) (lf 13577312605488510992464)) (node (node (lf 1677910037) (lf 10201653272) (lf 1677910037) (lf 1677910037)) (lf 104465954168982) (lf 68725987057749) (lf 1720444884831944766)) (node (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091067) (lf 1062977070777794724) (lf 3178773)) (node (node (lf 127005338427555) (lf 15301640282) (lf 127005338427555) (lf 127005338427555)) (lf 1153025970560958624) (lf 68727060930605) (lf 3195205))) (node (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (lf 62125695688745) (lf 16040714439) (lf 132507057660081)) (node (node (lf 32437539397651) (lf 15435874311) (lf 32437539397651) (lf 32437539397651)) (lf 11511308765289750265880) (lf 69825498701855) (lf 141304358969569)) (node (node (lf 6644080675) (lf 15704850472) (lf 6644080675) (lf 6644080675)) (lf 34638576148511) (lf 130857454854310) (lf 3211553)) (node (node (lf 89464347826477860678582308) (lf 131956697071716) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1630279) (lf 132507057823917) (lf 3375445)))) (node (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 1486230763086635074) (lf 132507192090855)) (node (node (lf 1812127763) (lf 12214255621) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 6241820693) (lf 140754200363192)) (node (node (lf 12684861595) (lf 12482723857) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 141302345490641) (lf 3227907)) (node (node (lf 99517413499043) (lf 123157516910646) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866551) (lf 16175145191) (lf 3244337))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686309) (lf 13758980293) (lf 9372026984762366017742)) (node (node (lf 1237015) (lf 16107044869) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 12765696389844770185242) (lf 139104127525053)) (node (node (lf 6375858207) (lf 16643981329) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 1876069) (lf 3244301)) (node (node (lf 56628003266595) (lf 138550948364346) (lf 56628003266595) (lf 56628003266595)) (lf 12685090977) (lf 131407546245323) (lf 3522875))) (node (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 6375989319) (lf 13577312605488242360368)) (node (node (lf 84626873552489231146975240) (lf 12080701492) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1515577) (lf 68725718556749) (lf 141304358887615)) (node (node (lf 10805829789) (lf 131951596797976) (lf 10805829789) (lf 10805829789)) (lf 139100906021037) (lf 1892455) (lf 3162391)) (node (node (lf 8486285992611741450374) (lf 16643981402) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644342851) (lf 13429788193594314162220) (lf 3162439))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 11216124826914660876304) (lf 62128917192783) (lf 9445818464107210014896)) (node (node (lf 10404224882845128286226) (lf 16107044871) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 15101321423) (lf 17249067233)) (node (node (lf 6644129827) (lf 139649252048936) (lf 6644129827) (lf 6644129827)) (lf 69823216672815) (lf 1908841) (lf 3227941)) (node (node (lf 89464347826477860678565896) (lf 15705358438) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1892551) (lf 139104127590573) (lf 3490133)))) (node (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (lf 4094009387) (lf 1679437) (lf 140203907735783)) (node (node (lf 1220629) (lf 688133) (lf 1220629) (lf 1220629)) (lf 33538930286613) (lf 1826967) (lf 8523833435)) (node (node (lf 14832378013) (lf 737297) (lf 14832378013) (lf 14832378013)) (lf 34638576115739) (lf 123709890896033) (lf 3350935)) (node (node (lf 125906229469349) (lf 131953610063926) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 15638257833) (lf 3424565))) (node (node (node (lf 368657) (lf 3441009) (lf 368657) (lf 368657)) (lf 15906218149) (lf 14832771277) (lf 9372026984762097385646)) (node (node (lf 10256632912558071889926) (lf 16912449541) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 34638307581975) (lf 53332555817045) (lf 1153060608667254972)) (node (node (lf 12819112095) (lf 17046683665) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 13134568226422340206660) (lf 3162383)) (node (node (lf 88859811084653856798556166) (lf 15301640276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248526497) (lf 1071986469458493610) (lf 3162431))) (node (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (lf 11745452199) (lf 14027448523) (lf 132507192107185)) (node (node (lf 88520954912905) (lf 688135) (lf 88520954912905) (lf 88520954912905)) (lf 31339772715033) (lf 139103322218653) (lf 140754603065534)) (node (node (lf 10805813401) (lf 98967321215016) (lf 10805813401) (lf 10805813401)) (lf 16980091061) (lf 56631493189671) (lf 3490073)) (node (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 132507057873069) (lf 3162443))) (node (node (node (lf 1187857) (lf 57349) (lf 1187857) (lf 1187857)) (lf 11879686313) (lf 14027448525) (lf 9445818463007429755056)) (node (node (lf 12483526811) (lf 16912449543) (lf 12483526811) (lf 12483526811)) (lf 101717107875993) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 93469629776035) (lf 12080332852) (lf 93469629776035) (lf 93469629776035)) (lf 11732696719070832476190) (lf 66528037642343) (lf 3309863)) (node (node (lf 8560118005452542083208) (lf 139653412798566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14027382921) (lf 9298240007368015970476) (lf 3342681))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342097980676988962) (lf 136355548954736) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1044949476048404616) (lf 62129856897103)) (node (node (lf 1187977) (lf 1187973) (lf 1187977) (lf 1187977)) (lf 3959857203) (lf 132506252353743) (lf 2039929)) (node (node (lf 4093911069) (lf 10201735192) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 53332690051153) (lf 17249018081)) (node (node (lf 29140078370853) (lf 131953475846196) (lf 29140078370853) (lf 29140078370853)) (lf 12819292335) (lf 66527500738601) (lf 3522857))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (lf 4094009381) (lf 5436448837) (lf 140203773485287)) (node (node (lf 29139004497941) (lf 15033475168) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608667668) (lf 8120868889) (lf 1711436586065690716)) (node (node (lf 4228128799) (lf 15302008932) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 1153045214564843680) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 12482986042) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248542909) (lf 136904835899561) (lf 3424567))) (node (node (node (lf 9887797121271134814212) (lf 3424627) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228259887) (lf 1695823) (lf 62129856913489)) (node (node (lf 12282224791) (lf 1187847) (lf 12282224791) (lf 12282224791)) (lf 11437260579116744491030) (lf 68725718605901) (lf 69826438225983)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 12685107381) (lf 130307497435301) (lf 3326223)) (node (node (lf 100617059377319) (lf 16912449620) (lf 100617059377319) (lf 100617059377319)) (lf 1153025970829459632) (lf 62129722662989) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 3441021) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 14966972619) (lf 132507057856689)) (node (node (lf 828750302635278472) (lf 15033491552) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524279119897) (lf 69825498701915) (lf 141304359002353)) (node (node (lf 2617548835) (lf 123156577386536) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 131407277777095) (lf 3408159)) (node (node (lf 57727649128485) (lf 139653010145376) (lf 57727649128485) (lf 57727649128485)) (lf 11953940561512599404548) (lf 139104127639725) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 139654620758136) (lf 129205167055019) (lf 129205167055019)) (lf 1663051) (lf 69826438291535)) (node (node (lf 1543675923) (lf 11275378728) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 16175079633) (lf 17181909176)) (node (node (lf 85837127663781805736280084) (lf 12080783412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416524441) (lf 123710025212113) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 102266795671606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325151) (lf 15638257893) (lf 3309867))) (node (node (node (lf 1630343) (lf 3309933) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 7315497029) (lf 140203773485231)) (node (node (lf 99516339658901) (lf 15436128358) (lf 99516339658901) (lf 99516339658901)) (lf 101167217803412) (lf 189124053827608) (lf 1711436585126035516)) (node (node (lf 6375596059) (lf 1917073) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 6778806307) (lf 3227913)) (node (node (lf 30239724216359) (lf 15704997946) (lf 30239724216359) (lf 30239724216359)) (lf 17248542897) (lf 16175145129) (lf 3359035))) (node (node (node (lf 1679493) (lf 3375481) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 7449747535) (lf 13577312605488510992432)) (node (node (lf 3825410071) (lf 11274616839) (lf 3825410071) (lf 3825410071)) (lf 101167352037526) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 53328528793625) (lf 125354526933016) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 127558718357668) (lf 3195157)) (node (node (lf 127005875298467) (lf 15435874394) (lf 127005875298467) (lf 127005875298467)) (lf 1153024871049330848) (lf 68726792429645) (lf 3227973))) (node (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 16040845519) (lf 141303419314353)) (node (node (lf 50031738724379) (lf 15436144742) (lf 50031738724379) (lf 50031738724379)) (lf 12416639157) (lf 69825364451407) (lf 17249067257)) (node (node (lf 2886000675) (lf 131952670539816) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 1071984270166769830) (lf 3277089)) (node (node (lf 89464347790445215167578120) (lf 136354743648356) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1468216364241534982) (lf 139104396091597) (lf 3391829)))) (node (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (lf 1053944579064430763) (lf 129206509478091) (lf 140203907735787)) (node (node (lf 3422740499) (lf 12214902838) (lf 3422740499) (lf 3422740499)) (lf 33538661834773) (lf 5704818709) (lf 8523849851)) (node (node (lf 14832345243) (lf 12483436602) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 123710025113761) (lf 3260675)) (node (node (lf 125906229436579) (lf 125356540198966) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 132506789404841) (lf 3309873))) (node (node (node (lf 11342651529) (lf 3342703) (lf 11342651529) (lf 11342651529)) (lf 12685025453) (lf 14832738507) (lf 9372026984762366017710)) (node (node (lf 30238247673875) (lf 16107217008) (lf 30238247673875) (lf 30238247673875)) (lf 34638441930791) (lf 12765696388745191309338) (lf 140754468831452)) (node (node (lf 86441664369572614550798358) (lf 16644186232) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504349) (lf 59930162520101) (lf 3260685)) (node (node (lf 56628540137507) (lf 139650460008506) (lf 56628540137507) (lf 56628540137507)) (lf 17248526521) (lf 131407546245291) (lf 3178813))) (node (node (node (lf 918828892453732484) (lf 3473785) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 7449731143) (lf 13577312604388730732592)) (node (node (lf 88520954929301) (lf 12214255623) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813353) (lf 68725718556701) (lf 141304358756543)) (node (node (lf 10805829785) (lf 136349643374616) (lf 10805829785) (lf 10805829785)) (lf 139100906021021) (lf 61029942616163) (lf 3227927)) (node (node (lf 8486322021408760414342) (lf 16912449626) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5033746499) (lf 132507057873125) (lf 3211591))) (node (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 10404368998033204142098) (lf 16107233392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639145) (lf 17114603743) (lf 141304224751857)) (node (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 62129454243941) (lf 3309861)) (node (node (lf 128104984289445) (lf 131956831289446) (lf 128104984289445) (lf 128104984289445)) (lf 15503843527) (lf 9298240007368016167116) (lf 3178841)))) (node (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (lf 7315234859) (lf 5436448843) (lf 132507192058063)) (node (node (lf 29138736029715) (lf 1089620) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782372) (lf 14966907031) (lf 8523833403)) (node (node (lf 12684861589) (lf 1187930) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665770) (lf 1153045214564942032) (lf 3416479)) (node (node (lf 125906229502117) (lf 136351656640566) (lf 125906229502117) (lf 125906229502117)) (lf 9371806279240076607646) (lf 136905372803301) (lf 3473717))) (node (node (node (lf 630801) (lf 3457393) (lf 630801) (lf 630801)) (lf 15906349229) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 10256632915856673923078) (lf 16912523388) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 11437260579666835947558) (lf 68725987057755) (lf 139104060407996)) (node (node (lf 14966595743) (lf 17046839422) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 13134568226422340206628) (lf 3211535)) (node (node (lf 88859811120685952352403462) (lf 15435874388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12416589985) (lf 129758144315562) (lf 3211583))) (node (node (node (lf 647175) (lf 3219847) (lf 647175) (lf 647175)) (lf 12819226795) (lf 14027448519) (lf 141303419363561)) (node (node (lf 6789122479188201341064) (lf 1106004) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 123160135041180) (lf 140754602934462)) (node (node (lf 15100813469) (lf 100066832859176) (lf 15100813469) (lf 15100813469)) (lf 16980091053) (lf 13208364209916567371846) (lf 3162395)) (node (node (lf 26940786663461) (lf 15705309280) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 139104127639781) (lf 3195211))) (node (node (node (lf 139273) (lf 1089543) (lf 139273) (lf 139273)) (lf 16174686381) (lf 123709085573325) (lf 1007715)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 17114587343) (lf 17249050865)) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (lf 12819325111) (lf 62129454243881) (lf 3375401)) (node (node (lf 8560118009301034123400) (lf 16108044400) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15637995657) (lf 9298226494919463764140) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc40234a27944e214a520c36906511c3e3878a40971f0da419983ca971b02a4150483580ce184c3a2880b10692e2e42e87dc971310d41f54b878d2e1aac430872910de28ba5c2c2a3054a0b5419983ce968b12345a24ac986c22b225c1c43f087615225c0c1cd0ae12dfe17b82ca96f32de45bec4db0be61ada5bccaef16f12dee0af84dd0a452de635b86b909ba2b225bbc6db0dbe0e3c53945ff888a015c26e85fe96eb11041f54b738a9e22aa5b8c4e713a92dbe31184850cf52db61c586de96d70c3c5b4c16101cd2d9e1ae82ac96cb0fcc2b54a7789ea147a3c2c62114ed1c8e3c2872310ae1a223d0c161159d1c9e3d087270d112c4e08e844516252d8e14083c696c309940ff4b5f838207f25aec17705552d6e0e182ce96b313d45abc3f109412c1601b80e6955b073c167487d8476015a40fc1ab0ad9000645c80cf1112000454f47558d761ae415681211465166e186868e800322e455688b90b36000415ec2d50d1d00062cd88b900020b5405a801500260ae437d86ef0e0a22f446088b5057a225459a8899050e0ce4152879f0e46207c58242bd85ae0af444642eb817a1a9a15cc2d50d2102f655d8860800322e42cd82d50d22033c000887d057202f4175875510ba1eb215cc705116a1bbc46082b90b322c145ab88ac960b15d42d2859916a92a7e189868e8b3722e42cd80b50d222a7c0d58b05059e225256cc8711031166e067831311110af62ba85a70b362d6445488ad057a14ac3028ad915612be65418818953f15d42d28599153e2be25aacb5511592d662ba85a70b3622a44568ab116af181440f86cb0e4621da54fc8ad153e22a25aacab111512d4e03383790f831d0c41987c096a306742d18b4f8bae152a58fc44d163d2c6e1818ace8e4f1c9c42d480790ba201a3a3c34705551c76033871d0e8d2c3e19c832096130a141514b0385ea1a4254fcb311561033e0678b028f0f17ac02b477f86ba1aea38fc7270f0d033e0678b0f163222445508895050a1dfc15e8b1b0f021c7c3cd8a9e8eff033c5878b090efd2c3e587889c969b183c364478390aa1e0a5a5c2ff169316c43484b47967e1aaa558c017002a2ac25a2c5eb0cf92d0e2f78b1296830e2c5694b3f944a1e7259ec605167714ac2af4b398a56158a59bc52b0c0a15dc2b04b3586fe0b32599c1c90ad92cc658a8780965f13fc596c6310db52cae1fa856a96531b2455d880e964f112420a4b2584c601ea591c59f0d15164e2c9868a96430bd43474b1f889e1b2258ec7b706892c6e3458af9802a00442ba85b115f12c66183868e962f21943cd4a9f802a004c54f868e96132c24581cb0311712c56432881a962717c402b477f802a0044347868b060e0c442ba8891111a0a140f882bf146e1dfa588c3110d211d7640b875c961f129c2528b0e957f28743028abe961f229438388b8961b16ac3454b0b87ea1282584c68b160b06ac5448b04960f1c84429475f90ba1d7a582c8ad0b6206cc4464ac58b622b12581c4a711392c0636684590d952bfe03380f70e7e1d8642f876095fb17142bb8a7e95f70a041e64af983e2223257bc19d0b52152a57ac85714ca1582579c7230f092bc6342879910e2210a577c5f500ad2bb62cd8aeb86221a32574c4e30d912b9e3558ae590a22b8e432886295c31c1c3454adf8dd61a2a56eca370f312b6e1c28a3095b3206c2b08ad78e3e209a56ac4e70d992b4e17782cc95a3123c2934aaf955e1e12567c281079d2b36301856c95971c9c3d04ac986be015a3fac85110ca1e6c15147258e4a1fd2563c6fb0d1d2ab637786fb15591fbe43287ee958b0c2c3484ac394be1e7a560c303033a07ea55fc6cb157b213c55dc87110dd2ae6541884e956f195455ac85310aa20f2559c4bf0d552ac62958540955f210442b4aad91821a5c45e477b909a1dea555c2fb0d192aa618f87af8e521eba553c6e90d6d2a961438aa3802a004c1514aa185f61a3a54fc3070546224254ec58d0d152a6e2ef86b895330c1c382868c952f13e42934a9587ea15c23ecc84d0fb12a4e033873f0e261e2c1034a918dea13dc2934a6994d21e6a547c35d079d2a36381868a95170d7435c4a8987ea16642b84a87850e0ce414f4a858f322a0e43888249503110402b4a7f8a5614fa53ec5cb0b9a011a538c43714e129ee2a7854b088617b402b4a7388da29ca53cc2110b8129de30f807a94eb18542e04a7384ce01ea538c4390d6d29be1cc839700f529b631186e70db529ae40d8a6990ca2142533c7a914cb21044154a63873214043714a61813a0a8a473c8e7114e003252fc723103d29760d982be94b71c440034a5989fe01ea52bc5b10d1529562ba868a947b001c0c68a3c94a71a644e54a5186ae28ca527c5bb0b8208fc21c8056949b1a744e54a4b8c5e18b403d4a498e7e291e0238a458e261cca521c70f014a29063868006947f001c51ec0470e1a21743984a3b90ba1c3251cc2bf109e28de43887a2946b160c29f4a338bce179402b4a31868e0caa517c36f0d9528b60db81b91457001c033871110be1cfa514c73f00cd289e3538a258e42219a511c40b081210ec2484a2185fa039a50fc1c50ae128762be8688943707242b84a198b061a2250bc9830afa261a50ac9bf0afa270a509ca1313de27e42bb8a069427284c4f4857d13d9284e2bc858313ed) (ReplayFast.packedGroup 6 0x2644344884f10e21e8c429885510ea215c420882b10a221943cd886318960f143018333068e15845f9897b03560aec631c29f02fe07ea620c13b019130ee4e289c918aa26444a482e10d12213c43887a310a6215443a8857108220ac4288865108a14ac05a8605186e2fcc15d8bd58ffa1a123eac6970d0912ae46f889f006e12ac4e182810b5e08040ff817700190ade30287d518ca1b2c3648a19056e14245ea44ab937a142c62a8991169212ac4e3834d006e030c46f889f06520cac006821102f605e407d81fd1882057407447fd8d3a26e2255c9c90c0a19040658919113a237435186970b8a1c2c3ea85050d961b2425589b906ee0dd43fe84ef0e39142e46f891b0a16292e36e86df0a02292a285cc5513222d244e2852b0de61ba44e189c70b8a142c4a482e10d12214442b88651082206c41f882b0a7e05fc63186030c9e15841358245035630ec0fd4c6398aa237c53180c88a1731544c880c3006e318c2854c658a56214442b88651082206c41f882b0a7e193c2b0817f18c9142e37989c30dd2271c2e286f5137614ac285853f02fe1d1c4bd82db0d12215c420883f1056193c2b08c6584d606ac0fc450b8b8a206c40e886510aa20ec433864d0a1630f43534c6391be246c44f86030dc6270427f807b041e17e23eac6050a5621d443b8c6310aa21043e5881d105220fc42e853d167a19343ea83d108960fba631c6050a5621d443b885510822074414883f0a7a2cf4326842707a20f92630c48f02be312209cc1390222058a62fc3e900ad317601b8b6898b700dc5b54c598b5a1a3262bc5a70d192f5661b864d104b2f5441246938b621a4a62ac2f70596070c629c8df113e0032628c5a90a91313e3718a4b94962702626c709091e19ea625c91b113e0f341e286ff06660d2c1a489c70d52015c2e1848b0ced31262f6867c988f193c3548c4595c620ea3c3c3e90a9117e61988329022a293a2f6c5ed0f0d17de2fb80550bf1310e16d837f1321310609086bf0d7619946174c3f8d5230f634c89b898771ba44e386f31386180c48c88dd0aea30ec4b1859d0b5226fc4de852b0b8a14fc29e855f0c9a193c1e8844b044209c41f7879110ba1f5261dc1b3137e189c4e04c398a7e150c29683e4986f14ac3028560986b07241654c33851a0dbc1904c31839e0b4a617c05300a217ea616c3f30ae130ae534829e9853136c26e8056984f0edc1d382ca984b15e43448ab90ac5308e15782ab023e02c2610c38901820b3260fc5490a96007c60ec1930019306e43288450d0930660c9854a982f1bac5864b25805a2c9260ac625072e1b72609c287050a263a537c07b14de303a608c39d181f140436f4c0b8316302c5e34c0d8a5627d2598cb3103e11cf642e873c98172b0c14f4af98abe2be429e4c09850e0a7a533ca67057d301e37286da980b1a5c3534c038aee14f23f8c8550fe1300631386da97ff215440e475b90aa1d6a5fec6ef0d1d164e382859297f71c1458c4bdd8d2e171459e8bdd0d4d1eae3e487aa97f316a40ff4bf7861e0f125fac4a312352fce16086810d952fc6390808d0112012402584df09c22fbe3808526974b062c1514abd957a1b225cdc08b01120da45cd8ba507992e6e045808917352fb61d382aa97d716342b64bc3811a021c2ba857d1786102a5f4c8770caa2f9e420883e951f022c0448307151d1f762d0867c8e831d040334731808e1cc442e87dd08292f963748b6c902b205c40a4be390a228725f0c17f0a7d2f7e34d83390d5528ee0038a3b0ed5289e50c85c5144d2e5e2958b9697bb2a0c4304bdb8d0615825ecc86d15960a7a5ebc64d10df21bc5eac87110712f4e05e86aa97a31a9c05e86c8979f289c3444bcd95c620425e5c5c30d712f261b486dc978f062c53f4ad995b21e8a5e2c3dd08091c8602580490e4213dc26f47218e42012c02484de83bf077c3274bc387ea24aa5e0c4a3126d2efe4958bbd811a021c1fa859908152ed61868ba9894a241a5d3c0a905452b5e0d985608e4324fc48d84e30976144448f869d175224dc347868b17562c6448785a50e4216c44854721976a24ac493852b0aea18143908913050a1ca60d986850ac22b5c42247218c0a02340438301120e02a4364886f10ea1ca439087ed105212645d3855e97770afc5dcc875176f21543d34bb58b5624ca5d8c875175f21544144bab8b321a2a5d4c93f12362ec44878bb512260b6c5db884f0e5221bc48f869d0a222eac48d84e30976022c0448baf0d6a2ea41e54bb792362ec44878bb512260b6c25389070d120234043857508160fd424f892b16d616044854bb5975a02240438bb3818a0be40734baf89c62ecc4388bae97671a743ff886f09661b2420786030b7224ba5d8c91f123614445d584bb127e1a745d884e3011602245d7872910de1b341b4835d07952ebe5d78bac9763022c04482d5151d2ebe42787ed011a022404386890aea102c206849f07ba038404e8498975b129c4834bab809601242704ba986d21b325d3c3dd07da101256ecadd05812e9617d891297470c2c3464a6b94d614fa5d0c1cf0ae52e7e0e78570944b289440e4b9d85ea0aaa5cdc36906de0f2c1a689169733180c2b04b978366158a52dc33305551c4642f8710880f0fd420347138e260f8452d4a499492019a5cac0a705412e4e0d585609723)) (q (ReplayFast.packedGroup 6 0x2714181897b050a1af452589c90d12214443288450f36218c46f889f0fa226f42d48a5918751f462958bd4884f0f4421347118e22001a09cc1390795109e327864d04e2109c3cb83e510161f42525c8df1236292a35ec0db076e1af2631c56518bf02d41f684a08cff237c44f83f50cfd29161388047148a1e4a62ec84d0f9d313e59589be9897091c12282be8f9b217c3e64c418b8617144e38b61869a1ae206fc03701bd29f60bd832894df21bc3274a618d3212fc353482b806e252206dc8df113e036c40dc9bf07ea167433f473f8c0615aa33fca1f00190ade2ce869081b731544c881dd11be246444e88dd1236227c06d82b70a6a16a4511869112f6271414282db0cfe206c4e4868910a2215c432884110c61e6c41f8a59078e0f24135828104fa270c302864f0caa170c2398a6112921cfc35c89c68e7f0b6c3448857108220ac3028a6310a6215443a883f10a221943cd82850d2e1b2c1bb83750e7d298e0db85330ac129862d4803702ba317c2064a599236227c199834d06960d2414f89c700ae05fc34b83e914b1206e36e86df103613fc01b8a6f04ee2d8233fc67f07761af646f889f187519fe2d48a2312f631544c882850d22271416d868910a221943cd87d51292214c42a887510c619fc6348691123629844e486050c82246c44f89c70e161a5c36484e30d7a0ccc1a583bd06921aac02b84bb0912148235ec3c502b6057c07d832a8cff25242d48691138a31544c88a2312f60b6c344884f10e21e8c42b884110562144432879b10c60a1418b891911ba246c44f86c30de61ba437a89c3138e1af4199834b0692312c14f8057035605fc1f482c3057e02e43e085610cfe2966354854d8b8615323e0c6070c12019c3e0837c8fab00dc07280e7013a0f0c151817f04010ade62a899111be246c44f89bd056e25243ea8693138a0b8440d89c914b21a244e18851050216bc43283c710c60ccc1a6834b0692271c02b869709161aa42e1867c94b3252462a899105c21814344885110ae21944208863107e31b44e3834d078e09ac5e5864e827304e4195481b8dba1b7c237850109ee29bc13b83c7079a0d2c0b147d5856e2d244e287d514b2272440d8c691291206e62a899112920b843448857108220ac41f885110ca206c4de852b0c0a30dc0d58a6304d6193c2e289c70e02319a531c9bd123607ec0bf853f0b8a271c530c34d0e021af252cc9c518aa26444a482e10d12215c420883f10a2219443189bd11be246c37986e91386271c2e28a6104d609dc327860314c6296437147d5938a31544c8894905c21a2442b8841105626f429585af138629f44e486050faa30da61fc00d187b084419447d5939227144a48c5513220b84344885310aa21d44288865108a237c44f87d5138e0d3461dc3291382084400647d58d2e1b2c15d87d494fb16bc4e189c518aa26444a482e1137a1ba437a89c70a17142c4dd4a618dd2271c37a891b0d7a0ccc61f46bd865604e41e2450b987a142a15bc9bd01b6227c01b8c5d01ce26ec0ab8a610d7a271c34989c5187631544c888df12360adc4e486df187a13fc2858a6f05b609dc4bd8347078d298601b80e718aa155446f83c3077a29842d781ff040205dc0ed825d0651298601b80e501ce04645a489c50786055c62e89bb18aa264448c889d138629f44e48c1d14c2286260ec6050a560774428885718ca219442085c70b92206c41f882b186e2cf40d581b907da07e40bf854107ba0f441f284050f9e11cc42686550f2a09c253ec0e702ae039408c8c5513221ba44e38c3d0a16298616d897b01f628c2285ca27095712fc4dc40db98aa26440ee88df1232227446e889f016a12ac29a85a9144625ec14280db13921a444e2850b05b61a24428885710a6213c432884110aa21c43cd883f10ea1e8c16082c306ee0dd40d581b714c2252462089c7183a09ac39f828113851cfe34b86050c9e19542e68b1f00ce1cfc42f87330ee629f40c780a7054530761e381fb066605fc14f4a618b5200dc60e81fc8a1716a434889c518aa2644511897b050a02d4285894905b21a24428884f10ca21c43cd87a3058606ac62588df189d142e511897b0b5200dc34889c505b61a241428851109e2194438879b0f460b0c0d581ff03fa0f0c0bf8a6101d1036e2d488df1236142c36e86df0a0213dc27f8a6f04ee09941e383cd03fe0d2c06d81628a1731544c88a2312f60a142d480b511be1bbc37a86f3138a0b6c3448851109e2194438879b0f460b0c0d5850b1896313e06481410655312e19983bb18c5142e46f891b018600dc2858c4e944706743a3450b89fe127c51144ab816a31544c888df123626f42958b49138a142c4e484ab18d62524170868910a2215c432884110c620fc62089c70d2e31bc4e182810b5e312c1e3813b06660d2c35481630b8631c6247867c98df18146364c41869a31041e44c6d8d2e171432786a904d60ccc1e34c6b895626f428589c91692271444f80c3006e1af44e382b71877270c14085af078e08040ff8347069205dc0d346bd806e237c48d889f069a0f1c1e4827704fa057403d805707e211f42028b7508861af215bc60518aa264444e88dd0d2e171463282b7143226ec16d816112f60d1c1e444ab937a2d244e2850b0956252461d8c6993861c24633c4a91375312e2d7828118aa) (ReplayFast.packedGroup 6 0x117c2b5419981f2036c46f891b07020e0c03d819906220c3c1d489c5129212a44dd84830ff906664e1848501f2036c1bf8991070a272446f891b07020e0c03d8369113e1f3c4e283c1137619640cc897b050a0b6c39f87a707fd1cfe1b486030e7e15d4344884f10e21e8c15f81ab0e670fdc2b94659938a121407c80db06fe26441c289c911be246c1c0838300f60da44e386970cb21b2c43a887310ee2154432884110a6218c41f87330b06171450c86a70c9a0b8425d847312921d560b085288cb3121406d860311be246c1c083830f3a01ea1e0c7cf138a270c24280f901b60dfc4c883851392237c48d8381070601ec1b4889f0782271c1a68659033225ec14282db0eaa1e9e43a88550f4e214c15f8689035615d4616475586d20ffa0ccc34d14461d5435c86bb0e8e30bc222819900ad196648d889f138226e434e865910ea2154429875512f60b6c39f85750d110f064e2848501b60dfc4c883851392237c48d8381070601ec1b4831707821cce39989bc8cef21bc36544858cee26fc07c80db11be246c1c0838300f612144dd8487108a27143ea83a90ffb13d429347d595d6237c48d80db07020e0c03d848705020e144e48369149629643fe891b113e15d42bc87d50bda26f2575c0db06fe264462182e112f625241a381611635296648d889f0c0631fc33c4a4b8696057c1e7484586223162242c48506220c3c64689c49053176435c44858cee036c46f891b07020e0c03d8829090920ae0ae83ce8cb30da432c48298cee03e462c481d88de118433d47d58cea118c33e4677937e036c1c289c91386181407c83690f9e27143ea82d50cee28723eaca15137e036c1c289c9138618141b487d5137a14ac1ff887510aa20744298a1d188625ec6208be10e8d1f5606d838513920dfc4c88369149620a23e7c0f914ad1cce2c887328e7f0fdc39f479d91be227c1fb8c690ae50f062e286970b06077448c889d07e6167439f86cb10ea21cc43b885510ca210440e87a710c620fc35383c10852193207cc0db01f2237c48d8381070601ec2ce8733938218a459543c18b8a1a9c354810d0c9e088c02387370e661cd4419885f109a1ee43c987cf0686319461c82850536312a07cc0db07560dfc4c8838513920da407c89c5078226f45118a4b12f620a42d186ff138e1a5c38489bb050a271432c887510aa1e743d382c1016a12a43ea8948905326fc4e18a150c0a1ff634486778cee214a1e0c0db01f2237c48d8381070601ec1e08709137612164e285af090a12a41f889490cff00dc20546598d9a139c4dc43c1937e036c1c289c9138618141d580f9138a0ebc1bf899106d20f0432c867790aa21d41ff46598af220a44298c37143a06ac170882b03fd0ffe3fe86ca878326fc06d83851392181407c89c50af20eac1d7837f13220da448c889d078225ec16d868910a6213c60e885510e20ffc43a87a30d9e2fcc2718427816a12821e0c0db0756237c44f87470322003207cc9bf01b60eac1bf8991070a27241b481dd1232227438286fb1386271c30286970d9621d4439887710aa2194420881d1052218c41f88450d2e18142bb8c370a56171453f8b3d037214f43548227084d036e07c80db0aea19fa09cc03701d103e606d85751236227c4df80f902720d2c1a480570782271450a85790502122c62489bc87830c442ba8694827303e44df80db0aea246c44f83c1138a28542bc8281137a0f2c63083c7061e04e21e0c311078e0a0433b40f981b62c444e28a15137e15e44de80f90cb215d446f8c1e877716dc2a540f981b615d407c828116560f0207cc0f9069a271c1a3897b18aa264414283491236227c1a5805706660eec06d857514b2270c36e89c90d2e295c4e2858305b626f41f485490a9e170c0bf8bd90d5115be2f0855287830eec33b40f98776036c2ba88df1236227c1e0828104ee09f44e1867706560ca457689c50b0626f461f8215038a064c2b7854f07e60fa403d80f900ad19de06d8575142a2bac4e243c18776036c2ba88df113e0f1c18889c51912324a1ddc89f11be036c2ba83c10cee0eec64443c18cee0a041e080db0aea285434889c494970b5416d8a4a8cef2c444e280db0aea246c44f8c8b06960d2402b8c8f0cee325a648c8550f3919de24586770886324264bc9c50aea270c2c189bd190a2702647c5751236227c4df8a150af2122c4de85ed0ced322e6478c8b01b5323e58889c501b6285438489bb191e036c4df8579137a0f1450a857511be246c44f89c10bae0ca42dc8677041e082422e848b00f6055402b4c9582220f22649c575137e28542bc86751382175c4de4c9187ea100a647c30f191b12a44a44c8b8aea237c44f8c898ada29f40064c8787d2154a642c5e10b7210d42a44c83822e0caa588c0db0aea2c42640c145065531fe2ee89c096271ae458986ba8bbb176c2ee805698fb28cc35c4c7b84120ca239ec73d00cd31e627b86de98ef134c63ac3410d5531ce1298251057d31be1bb84ed0d9931b60538341054131ae08582a098d307140064c6788ca16e239cc04710161ce2632c6a90c9e088c1384c3b824214825eac5c30aa1296633a843f0cf5292e511897a902720fc4208812908b26f440dc5a70d21036e44f88df01b6206a3e8c15f07951e6e34b86a88d7b14ac4de40db98aa264406d82d50622))) (q (q (ReplayFast.packedGroup 6 0x227c48d82e50316302418c89c117c2322e25d84b497971a242ba85870b0216244de89bf13860fd42f485710a9605dc629490397e6240c4e389d7141a139c5e588fb19152f2e27384bd117a23f4143887510e621e43a587b1102a129425984b501de03cc0788b271935240e5f98bcb1206139c4dc8c9913a93286252894a993f18143ce43d587aa0f9a481cbf30d9a0da418b8903138a292c2528c9d98ca255a481cbf3062e327434784a515420c4c4814c9d91f62a844c84bcb90f2205443987b110ea0a1c18b8bcb138a22e447c89d5097a139c3a584a5096a12cc07780f301e2103c59389ef1402312c2ef86b90d6e16fc091823104c2137c109844102f21542593c3db0a5e1c44003876d0fc60544286841f164d2f2e5e584e7137232662528a9f12952f2e5e58c99094a326e345868f15420c4c4a789450b1a31044a84c99937a27046248c990d1d28ee51d8150993326f42c682fb137e31044c84bcb857a062c43a8c9118120ccc64c8a5517953266295887519220a1c151868f192e02a41898bab12a1325e5d589be979721d45ff8bcb0a7d323e4b18c8f094625c2649c0c501c5323e4b1868f062612944a0483188a629222eac5d5008e20c2646cbab13f5322e55089a0991324a44768a48957b2af43444c7f847a0682634c5e90ce5319617c8c61818a0b3262cc335030e0a7a0b3c1f503e6059c0df4c558b4a1a2a398c58d13e911263a584b3096a14c420f844901de1cc2625c5df188716e435b86b914e2310a624c5df0d6e1ae42a484411887048c26f4c4191f60dbc16b81b317732ee459e4c3f8b3e152a61cc3130d2930de1b782c0984b306c43986c8983f0dcc1b88a48983b0c043474c0b81e628fa48fc91f00161f7a5f9c69f0d4227625f0c6b70d760d845194bdd8eae1d025ecc8fb178f306c4394b9782a21c6c3b747e1882a1c543f04b898a56306a5bdc52d0a5e28aa5bcc7bd08292dde5bb82df05ca25da5bbc95d05b6257a5bac69f0d3a269a59ec28d057d2c4e4f184bf13a92c46230846b08152be610885f895d711dc23a8a489207240c4ad4a8f951e257c1748944951f0b8416f894094e7279c25f89d894b307342b94a4b933e26cc47d8a0e945f08442ee85ba945b17742dc4a238d3626ba481c94711f6251247fc69913a1238e47189fe91f70dbc36648f793e625d44fe8b97134523ce00e801b055d23be34d8697136d23ae2c2858913dd238e2e289ea91bf25c44d98989119227ba46cc6990d36269a46ac283047208b42dd48d18fbe12fc47348cd8d362f7c35385c51301232619c869b0b8a21c459f86a8917f00bc0168572910f16e442f860090bb05e442e48818b121a22438c18b150d21be15782ad0476068a432c5990d21217e2dc82330b81217611781a090ab062453f48138a1a204c32b484d8af6302a425c70116f121262bb8b3c801b22dc0064847912e211a421c8bf1085210645d88409067230c41948179166205a405c8931015200644588008fff22bc3ff47f991561fe23f2c88f0fc91f7e45187de80f7221c03d47c7910e1f1a014c019005100e600c8038806701fc019403580fe00d2019c021006500d6010803480f7220403d400b801601ea006c8f70019211e46c800c908723fc006484191f60032419c9030019205e479800c901723540064801919a00323ffc8ef00191fe6475800c8fcb234400647df91c600323e3c8c9001901c6038800c80df01bc006402f805e0032016c02d001900a6014800c80e701cc006402b80560032023c7c7008d001e3e380068f8b1f1c3e240679016019a38cc80b0e311cde41987368e3720cc38d471790661c5a38ac84d0e291f2642687f88eeb21343ba4757909a1d5a3a8c84d0ea11cbe426872e8f7b217c3ef478b90be1e2a3b9c85f0ee51d3e42f874e8f6b21743de478990ba1e223a5c8550e95026e432809a8f632194400476990ca1ec23a4c8710e911d9e43887fe8e771f2439d47658f921ed209bc817026d116e420845a8d0b212c342474b908e1a123a4c8430d091d16424868488b71f9422d41378ed204da3a1c767026d043e3b2810e81371d2404d473b8e96026a033c74500cd1cde3a18066808f1cec02347358e6a011a38dc737008d001e38d80068e331c6400347178e2e001a38ac715000d218e2bb8bdc8f8318143e048538a562be2422c025145920fe0448b128ffb00bc5bb4199802a06623eac52b18491f3e17c8c208f4f15ec5e347a38e022dea05dc023017509ce041827284eb020c13a4151810205420a9c08102a502b600980ac8f3b1a7c5174271810609c20c7c015031d02fe01180be837b00940de41bb804a06ea0dfc025037d0fbe01383ee87cf005c1f343e5802e0f9223cc08508f100ce008803288f7021423d4035802200d23c2c6970d951dc62d286908e7f1bec5b0470d860e1d1a32cc3031445124637d8a8e890b007c5ba43ff811a1242058c01b016102ce00d80b28507022c1414039805200e20b1c08902c50fae0178a72819300ac06441d9805a07620e9c02d03a506a600e81a883af00b40eb41db805a076a0eac02d03a90f0600f83ea834f00740d341a3803a068a0d2c01d0349068600e81a08753007c5c441998a5614c42998007031e1c3442e877081f31c1462c40db81b6237c48d8381070601ec07c848503320a043c285970cf6) (ReplayFast.packedGroup 6 0x323c4f3476b862e240c477876b1626259c48488cf12ca12fc5b88bdf06e60dbc1b888610ece2aec4b184e70d921294259845309461cf43d682ec96271dac48182d705ca0b8c5898d2d062e23bc5b88d0d13a92c4e3b582e305ca0b5c5898d2d932a278c60e894c9a1b264c60e894a96271dac16a82e505c6240c18b88ef0d1e107a255c4cd0955107e1b88373050e275458988f9126a139c5ef886710c221ac3a587671576205425984b50d92114c1ed80ef0e3a1cdc3f1876f082a054420f850c8ed7240c18b88ef0ed6259c4b28b7106de257c6868d2b92ce32b625189628ed7240c3b58d251a4e26ec4e58287067213145ef8cad10cd349e4e5831711de349a694c851109e1da455d832109621b32693c9e3137613145ef886710c22c1c55d86890d9615d42c0860316562772692cd251395345e3b48d169a4b0dbc4ca8369050e0ce44dd84c517be219c64882a10152348e632894c8ed70c5c48188ef050e0ce43b58b711142238448e89b9099a2f7c43087af15760c7c36586cd160209342768cee96e312fc2738bdf017a1b32555c4cd17be218455d84a316e21b323b5c36f14561dac4dc8991097e139c5ef886710c2324455d88710d9226f4555858d0b3e347e4df860513851dae1b8836f06e60a1c19c84cd17be219c430886b19221d9c55d8815154630246618c59054221c40c080a50152347c27386c909661d2c22983db118a1dac67448c5882a1f8c02388c5000d1dae01f841f0a1a05443b5873d11ae23a4690c3010ee1347e05484cd17be21843d788e1123a33ec64d4a2b9456313e4dc89c5097e139c5ef886710c22c1c55d86890d9215d42c08603189d28ae1b88373050e0ce42668bdf0946219c43089d5117223e449a8c910ece2aec2738c0905421b24259874b0302029422983db14553476095809501ed346e295857b0a8134660968cf49a2f024419188058496081a3d9c28706722f7c354843115521364082810b06420a8464887b289b3136438d88049a2b002c3f24d13854a02440564d118016210256ec7391a2100060008aa315ba2252688ccf50f1e01841034d0f98ee2cfc6364aff89d613b414383391a1e219c4308c910f5e2aec1508321063e1b2c04f8afe9a1f13ac276828706722f7c35484d11552291c39c8a29105e343c365887510e632443b48cf50641343e1438339049a183418f85d30f6632444384aa9850e2aa2686caa112e1342e0b4821b040d34262cf8aaa99f31cdc67c8753000a02b2683c27f0cf934160c382a49a0706041034d0185f61dc267fca9f119533f606280e499f70dc41b98287067213ac67cccc1145133de0c08a3e82e705cc0df4cf5850e3164150871b01221d8c07b4c8f99ea0b941718c8f141d33d62668bdf10ce3244143833909460a8450780a9191d32b66488cad054133ce143886710c232443a587af06420c7c0ba82070082061c07b8cf1814a0a92675c287067233bc580887510e632445718769198631645ef832109aa33ac3af8b9099df0a1c19c87370e7a1d8c6778bdf0d52135426b8b911553316410f8aa90f3133be143886710c232443d78ceb064133b605582a499d70a1c66182a1014a03da674caa11289339e103832299cb261c302898299c7128c4bf4ce18b2a2caa389ccdf0e921504148871299bf14bc2968710901b1c7440684f299bb2f7409982c099b709ac1e64bb98c0a06cc5dc86ca99b305ec1094cd78e92206429f4cd5804200940f8425180fe020c0fa4249849209440f64bdd858231cc5ee80ba99a72a7c4a94cd186260bec4a24ccf8152333654f888a99972a7c4a74cc99156331e2ef88b283cf19340f38652998b193c326826d15d5330e143833701560a8209fc13f079531fe2a7854902ee31fa660c7610f16081c1918cbd812203da65bc5d70b16152a657c5c708ee193264cc1510a191c9e0c585870e4e3022625c18b0a852bfe1268afe9207240c574c97b12fe2ba4251898895d325fc4bd84a50d1e0c4c4a1490397e6240c4dd89e713ca259c65789e305ca32d44ed8c4b0f322b2c55d885b0d1215d42c084a713ba25345958cbb0c062ba2625cbf31376259c65a89db05ca279c1438cb71932272c27884ef09c626ec4b38cb513b60b9449088a511ca0a1c05280a9129a32f443a8cbb0d12214460d89df18963124301858f0d9627741b88cbf8a6214cc5154cbb9976259a65ec967160e1a2465dc5750b0216244ee89e107ea2cac2f486210ae212842a58177018a074a65bcbf31376259c65a89db05ca0a1c64c8bf31376259c65a89db13ce02a44a68cb70d9a23ec1b48cb998ca265265bc2e510ea2c1c34485751892277a65ac2e51242229447282870316161c3448851162a2c5c60d8ca3054614b4297852b015602944ee89df0e1e2e441f185430b8e2784659c3f50b2a32c630a856a995f240c4dd8bf3195e31544ed4caf92ce0a1c65787990e9214ac5d589dc995f062c15e8287054632b60548a9f129932ae2c6859f1953277430289e099330a841998a9b13bd240e48189c91932128c5074c9999322722653c4a512b53296135865499331294647ca9f12b5240e5f98c8f1206326427384cf894626e2265c4cf0996291a651c2e518b30a1c62c4c998946323c17289b9138e2f2c428884f162e1ec455d86cd0d92328c64c89bc9947180c62589c09933)) (q (ReplayFast.packedGroup 6 0x79636486030c0a34944b54041889202fc3b580410e0a1a7c5b8833903ca0f6c27684eb089e13345ef886115761b2c470891d050e21843d7831f049a019c39b878f0ec633ca227c69f14750f6e19c869f050e1b3443a887310f232445718769102a35145ef8c770d520c8461b8d3f09a213342e1873513861d442e289bd03d205fc68941e98b4a152a0f2c69f16e20ce414381e50d9a07a42668151040b2cfc5ef41e985c6081434f82871a1e2dc444e88dd15fd07961718205050e343c19c887510e6324457187691a8a2a1c62c8bdf06420c7c0c084d115b905461718b8c80830dbc382804109ce054466884ab1372247447084e713a60a1c19c8bdf10ce324443087af10d22f9c36383db03ca07a42e6826f0a12194a0f4c28717be21843d7869f06720dcc05584eb16f61d8427380a501ee0c8c4338cfb02ea1d2a0f2c2a503d207940c585090caa35321edc2870672139c34f8a87054231646618d4082a30ce414382e3040a054446e84cd01522f7c19acb3f05410816252891882a31a7c14382e31a1e139c19c815117be219c4308c910f5e2a1c1508c591a81054634f828705c6343c36384eb09a21334283889d1a86270a020c36f06721a7c68c8cd11a9221844358abb102a1b2469f8041097e354434f886115761b2414388671922351443588150ece0dc41b9868702a2130418e874b0966132c6a783db008a2de45bd41518d3e1b241b883731386182c25640418d3e35244308abb0d9235446a4886b102a34fc34f886115761b243d7886719221e0c1b8836f06e60ce41438151008201140c38335095626e405283d516f61c743a08c9d0ec21fac397877b0a1a03dc019847b064618141378647040a06fc0f743d58c16274a0a8cd4910d6205469f869f10c22aec36482870672219c6488d451a9626e40a8804301560a940c583d51a9e2dea1eac7f10f9a1d2c1ea849882a31a7c3648287067232446a2837106e6132c0c582a5014a1d2c66f876d16f60544227850c8997353c2658d4c9a97134c6a54d5191ea181443288ec9a7f24642668d3e9a9f182c6a6c77113d9352e26884cd183e182c4e14d4986721a7c5ef86a9099a270c2e28771137934661b783390d3e0a1c1718d1910ce21846488abb10e20a8436480a91322270c4de82fb0c0a2c9c4df4d198d3e0a1c1718d0f06e20ce45ef86a909a2133425f889d123223744e185cd183e1ce4305878f0d9221d44398c910ed2156e5438d190ab5351e13785cd0c9d351600980150549350e5bd8c1f1a0a09bc2e6879f17ce194a6a0c18119f512b639b87fb095934fe04280810a1934f625f8bde9a6f080c301860d040e1e3c39c85bb12592bae0428aea9a571ce40c58c4f905e174a593c58d0d21112605f876b0df6271c45e88fd0d3e0a1c4eb84e7097a112443a887310f212943a587b1102a256426084b3096a0c4c07980f1164e313a693c31310c934962cc8b2a9a470c044324c998fae0fba5e5c1ab1511132e514873709961dbc64c44498e0a2824273869f11f61b242248bca9a0b0b8c5ca8c59148d32b6295874a88bf117c1ff4335850e0cd46824c4f8ee227c25e5c60510ca27ea224c2fb083f1bec4d040bf8d3e02fc5e5897113c6112417189d5083e2dc2555c5d70a9111264f189710d3e112455589c4979702fc5e5896705ca34946934bcb97960b946564bcb9a5602fc251869f189d28ee5b889b894572b945ef44498d3e28aa05fc76b017e21d4583844913ca259c4f182e50d12162437f89e0889302fc3b58a3b12e228345e582e30dfe34dc50389c5126a23e445c897110ee2f9c43987b10d3e0a1c69189f90afe18144ea84bd183612cc25a84490a6614c4079804504de001c32a87e308ea105269dc55110ba16fa691c9c511f222e443c881510e61ec434f828713aa12f460d84c1096612d420780f301e22c9c50089ef0bbe16fc2c78d0390ba152a5e5c0bf1476271449a88f9117228344b88879102a21cc3d8887519221a7c1438c59198634dc4ea84bd094a306c25984b5081e03cc0788b27140227bc2ef85bf10ba152c224858f13f128ee51d84a3138d28ee43a8b07195a0b942518bca889321e440a88730f6221d434f8c1b098212d422485330a6203cc0788a3b0a1932ee2c585e90a95130626080ef0969108e25a8423097132d620a84b899332bac64c4c9d82a21cdc3b74c6b83960b2a3abc28718d5156e6818322817f1a7c64e89e513c626ec05f88fb0d9a0da42538d23132902fe4dd84a709c626ec4e584ef09e21a7c4b38cb513b625341728921114a23941438cbb0d122144427885b183628dc65c86cb0c0634b44ee86110a66156c2988a290e820afc388875701e6029405f873a9a5b163c5954cb986d20dbc65c4c9d9a6e34b464e869f11f626444a486cd1a730be41b48c60993b1a7c366836911f6128c64e899e9a6f139c4dc84a313a934d62ef86be98d70cdc6354d3389462642698c4a3126934be2ef85509a5b129425489c4972b0a1c19b8b949a1b215c532856495d30c8c10185ba8007000c103476b8ed62ba261bc33b0d52087c18f4b7b86e60dc451448558ba22152589c28d186d28e62c081b314721a2218ec86710c21d9c25a84b301e60c742298b7b0e95243e487800b1015240e59e89768ed7240c3b58b12882310442594c8f88da18f2589c9751392) (q (ReplayFast.packedGroup 6 0x227c3b589c082e7138c34f8a07141224cc45b82e50f4605cc42886890b0e212c4f6417385ca22d447a8287162a2c5c65189c302e627b40c5858705461a2405480a510ae213c3898af30e5a1e4c019833783ea07c4122827282e722dc499876b13fd03b65c6869f0ea233ec07688fd127228345f482e50b12214442b884f15e62aec36688fb0d920da41b983711342180c302860b0e8228a44fd872f0ef620dc4ac803302c20be466d816681db1a7c1438751062e03b40b988bb126e255c0b088d510ea21dc5ff878319222f9c4e283370e95235649b88bb0d9a1b2452583690c06280417c83c9079a0d84527825511a90cde19b876b1401130e25c84b301e603bc2618a3e866f255c0b0893511f224dc45d88b90d3e0a1c28289ef11d6062c296852b0a5e2dec52182d505ae0cdc5ca8a4717221cb43bc87e90e1e00cc0528b85054a09ac19981ef079206fc1b48bcd80ca11e45e64b95843209bc2e48c290cae11cc2944337850e0cdc6764a43850e316466182a314862e425bdc3e30b8e312a0b9c69f050e0b942c4888110a2215c4278b15162e2bcc55d8aa30d9a23ec36483690c0618143058173172a33cc0c582510546029466a869f0e262dea679c94f18ca265a5cacd2d115e24ac4fa876b95360d84425417385ca2524679899102c226f417c872706660f22076c69f050e0b8c3b580ed02e61b32076c76b05c61a7c14380ed0d9205ce43a8c91138a02a40a882a30666062c4f78a9b140103b61b7837106e624d447c88b905c61a7c14386030c0a182c50089f916f61d044e2881f0f161dec05489ef11d6062c151879f0f32297c57987af02e60fd42b981ab03da1914625853f07c614bc66f8c1f040e03b419b83228ed70b8c34f82870b1222044288857109e2c5458b8af315761b3436486030c0a182c3b58b95094e26f25caccf302a234b41998a9b13e91dae1718b95050e2a8c62c818b04a20a8c05488dd16f61dac60f4cfb8d3e281c50482e51a0a1b3443a8bb7160e1a242ba858113ee33ec4aa816107ea15c40d58b3d133a2e7c0148bb29a0b22dc499836906de267467d895502c20be41e4835f159230a4244852899f7129c4e14cf182c22eca5c6c75119e22e320f2c32103ca0c7a679c9c1103e26fa678c4e30d3e1c045068a0917d20b94428884f162e28dc55d8cd10d96180c30289fb174a25641fa8573094206ac0628b3d13412e9617282871a5a271c4f880a9174933461b4836f134232e463289589973129c4e34b8d8d3e2e3465c86cc971b2e3465cc875160e1c045f4ca0d14120b944404b8d8d3e1b24301837106de0dcc1b4870111fa24e45068a0913420b942c486050c161a244fd8b7b0e82214442b872f0ef62bcc41b89590066058417c816704d60f14199872713e2163c2b681cf108520de58b8b150b120b9445e893911fa0a1c682876b1a5a27c23b5c18b0b8e0a8c29f809f19bd1d463b58b8d0e0a1d444c6897f197220da5e6c60d04da2f325e5c4d3067a1aaa41bcbe90ea2261c5c6898d12fe20dc4ae4903867623362e686a8906f1a7c41b86cd10ea21dc5ff8bb7175e2f9c4818cf119e625dc5e589830366077c4668cd0979721945e588cc99e733c441b869f0d9a21d45db890310ee2f9c5d78bff05f621944c18cd103bf2cdc2e281df14fd33c634f88370d9a21d45db85750afe260c67888cd03562a52481c6030c0a260c2cc856d03562194466c2d505f6240a41bc69f121a234c448837306de25dc17d8cf1106e1b24439887715c62f9c6a388cd09a633142e28cd0919b1dc446648379126180c30289830b3220da678c58519a31dc44c04cb989ce25f2655c1f303e2088413948378ada073c45f483586e20dcc41a4613906e184a64ecaff12fd2fa63a8876b13161bec5c64bcd97d21b2a5c6c75112fe262457fc4a312f506b629981ad0ac105ce13785c9031207b40b9853e903f177c2c78d030b751d463b58317050e01044608901127a25d43a888ef0672156c5078aff05c61c145058b8d13e6062c2c285c50d52219c4348bff0f0632445f387a7189614fc15289fd0a5a14bc4e483e3095a02ac052872d0e2a166401987351a8e09bc301881f03dd2e362ad8a0f15fe0b543b84b3f979a143257fc9750ab6283c57f89f311921c145054aff95fe2b2c4368a7317bd2bfe4ba855b141e0ce414389c902a2256c56ec3130ee128ee40a850c8ab7156c4f3475180821dac50886fb0082191e4f38a0f0ab7128c4e443db811e02ea05fc24703e501063b580bf0e0a01043b580bf0df6279419c896712422294472869f050e27841ed89bb0ab61b3458086cb0c1a191c4a683130ea2219c4308c910f5e0c840978a290e9612b44ed8cab0d211d464ef860306721a7c35485c30b8a276c2dd8cab1a05191e19c828705c605443cc8acb0f5e21b41908bdf025e1314677455b93760ce449088a5050e21d44398c9115c61da45ef86a906420c7c61b84c509aa135c2e185c50e361ce44ed84cb8ec61e3c0f4817f054a029407b874b00c205d60ba8206895b062c6788cde889f1ce43c78339050e156a1edc76b017e010437d836f132a0bec4f089e507b6259a224c5cb0c990f6e1ed8cb912990f6e17188c90ee2276a0f2cb010d960604097824d1525010605f876b089201044b184cd17be218455d869f0e0a25bc0f284e712c9) (ReplayFast.packedGroup 6 0xdbc322864306e20a1c0b38c1f0e361cd439c860b0ea61dec3c786c910ea21cc43b878319221da454382a1089e060468b84c50e2a02b4209874b07b214c422d81bf0c92192c06881f28c8b1d9444a46438eca235a0b3c37106de0dcc34f82870eae04143cf879915e61ebc55d83230d92181430586450c862f34103878f0f1a059c0334bcd830205bc0f64a9386721a7c14388b5126221ec366887510e62b8c3b48bdf0d5230dc1908a9310db0b5c4364a93820a10c439c882f192221c42e9487b86de21b64ce87658e0e2a821eac3c904ae08dc14141e18e261d441ea81e1179a24dc271876505aa0b8c16b8957133e31840628389070e128442083f100151d9643681e1179a24d447c88b906721a7c1438c4f09de13c4258886710c232443d78abb150e316418f888703022a4a258c4f109de0ce434f828717be240c25884c709920c845238765145221ec4434c4f83c22f344ea4ae986721a7c14387af15760c844438b01025e33ba436c1e1179a0da41b7899f10da0b541718ae891bf1714326486d83c22f3449a88f911721a7c46f8acb10da2f7c48189d509de2bba46fcbcd06de267c19c8287054202744e2815111bd2f3619c869f050e0b942c4888110a2215c4278ae3162e1da45f38abb17be1aa44818d45053e221c3ab85c30b9606045e6831f1a6e1b2a5e6c757050e0ce46a2869f0d8e23545c8844f0f1212c467341e1940e0b9449888b511ea0ce434f82870a0a2f340f0879915961ebc55d886d063e0c843658bdf049a04bc2588ceb0f6507865038bcd05ca0ce449888f5050e0a8404e89c302a225540f08779133907861728339050e0a7c0f0833905ca0a1c15080a502a21a7c3658b01189e2f7c4338bb719b9313e1728be9850e0ce424a82a0979b0b9445b836f133a2f34565885b0d1215d42c089f707ea15c45cf802c979b0dbc4ce82e506720a1c150809d138605443bc8954977310c45cac739189d237e4ab877982c21cc21eac71306721a7c14387510a0a0f543bc86cd10ea21cc6488b0715c61da45ef86a912060c7c19085c30b96237c1728a2b9456275246fc105050e0ce46a2869f062e2a1c440817f030224d446f8a4717221fa43c4854b040e15d45e6477986d20dbc3bc82d505ca0b8c4cf8ae998c2255a3bcc37106721a7c1438ae9154631643bc887510e62c1c571876911022f7c35489350eae172c2278a2b898a27123bccae906e20dbc1b9869f0d9218145ca8a2b0ef12e563028603062e2e5446f8d2d13f12e56305860518b20a1c551837106de0ce434f85891102214442b8ae315e62f7c35487570b96191439a8c1f02cf1dec010816695df131c2648c1e945724d448c8881098a28aa451c8610ece12ca3bcca870302316449a88a3110206fc4288aef0ef12e163b2886c95df0a1c19c82a115c61da45ef875719812ba619c869f050e1e6456587af157621b442d86cd0d922f7c35489031102180c3058a010b86172c45c88f9126a307c0828ae8914701fc0418935111f16244408aaf03e520d607980ef01590f5634f8a0711ea24c417289c3111e1e645658abb10da216c36686c917be1a24262858107aa20d2447c2e506721a7c1438a870542054404e895502c21cc44ce836f11f6078643a8bb7160e2cf40f086888e630be464947138ea203b438989730df2223c4858a4b12d91c4e0768751170a1c1c3988a09114627c40c5858513e222f449c88fd0e0e1a7c1438aa1153e1a3c4d0895905aa0dbc57782a30f3e1e6452f8a3715760b044438b01026602dc5148713138d2bbe05489c691471a7c5508a9d134227ec1b782d717711cc657787071542323416b82870e62228c43a8c911729228e143870715421a1c34f8731191a0dbc0008173110e2c045f4818b0b0a228c2788b950f3e1e6452f8af3146e094452182c11452331c5258cd3016e1c4c4e04cc78e0e227c66680b70e252e56383817317d2062c5ca82a31496333c44f4c8d82e6225c525899a914727444518a4a97d322ac52589ea8e631c1c15e8707153a138c3d181730e6221d45db8be906de2cf40d988af10952fa65c687071542266a398cb8d0e0e2a844cd879d15c218143984aef8e0e2bba5d2c4dd0d752e160768751170a1c1c34f8aa1134231046464b958e0e2a844f5899b19a6062c16b82a3015227025c6c7070e4f1c9c2ef8bf10d6d2e16383869f175605cc5508b85149627d4620899a970b1a7c4578c41112d2bbe49988b7149627fa076c0ed12e61d444b68701111e242c525cbe109ba292a3a2ca5f0e89290e010802511d2062c0f848d5810a020c32a48878d3e0dc441bc60d0d9517ce2f98aee8ed709440c589248e5b2744393c76b0bbe1c8600e801f0aa105ce41b8089011a1c8429440ed971a1d4407684e302e61c9c45d8937141a1e8c5258a008e4f138c34f875105ca2204428884f162e2aec3938cd10d96180c3028a0313f62e944ac81610a4e34b424184890832221a393c2e51102214458b8ca3050e2a8c42b8af3162a162434f87510e4e330c46a8b8503162dec12882a3148e02a43968c1b006614b429781f1004a290a5c2c4e31156249c3d189eb14972f8463e835f185123563a884e3106e235400e801f198e154246ac75109c61e8c425483781120234293472785ca138c41b87270666246c44f87a318fa270241bc9bd1236))))) (q (q (q (ReplayFast.packedGroup 6 0x33ae1a3832897ab2f544554ce984b60a0a3fec6e90ff922ce4558a9b1165339e30584eb0d91337638086ba99b712c44454cd1891e334266ac37518e61b2a669c20f0b75334600f80190819333e24f8526998f05841e64c9b8032007464d4cc1914e123c2064a6b8b0e062c5358688996b13ec5364c9b8502080264cc62519270e3436e4c8d8a5a14bc387424d83160932623c6970c0a311a03dc50109fe0e3403d4c598036006467e4bcd979a0032627c599115d31063838b1897d322ac5e6c1df0ffd117e00f8019009e102422f840c964f18bc4594ae980f618b44594a3f87c60f8451f4ac38e922182558c5e30bc2015a554c36306ca015a540c6b90d6e0d8c1b28a8090fb1ae435b854b024621f2342c7ab0d092a7608b832e9527062c4ba4231865608c41984a77850a15dc29587a7036620645418a370ac20b0c15f81310f8129a63268ab50d1128f60ce854a911b2c5441d487b97fe324429f886d8d060a7a431c7450a79214e491800b11cd211629782890e9520960c28a3c8f9b0cfc2e886a88a0f14bc1448c1a83bf1a5c2e2852b0aee18140ef86c90f9a157c4298863104e2ebc00b842d162a2b8c41e8a7f0d522354326810d044e011c58f85070fd611e23e6c6050d2e077c36485770a56171422a8825107a20ec5ff8ae30a7a1a9c1e88c99085a1f3424983e4906b0bd4165482f804e20ba412c6970c0a077c3648455004e1b2c41281350aee14ac2e288d50c9a1cf438e87e70fb620d429e8a5f10d21a9c214850708f120d622a83d107dd077e30285770a561a5c2e2887510e621dc5ff8baf15c62f9c53f853d15622cdc0ef86a70d5223543278227085a09140868a44905f291c33b48258c0a15dc2e2824f048e2cdc412864e8f6728dc3a482c1057e14c405b80b910891d1e18287468ee71bbc54f474f8dea31e2389c141019119de22a864b826a28a2322c09f05160a82321c7051a11174e2c386888997002c01544b182c203a2256c4ef1699116e30a856c889f121c53b44118b021a221ecc703161909361518ac31a35079e246852883cb0ee4294416790a21a22051c6030aea2af202fc7510e2600044b780a3119e223448483390d3e0a1c4b1805f12e2059c36688870d962c04301860512da25ac0f2886710c232443d7831f064204bc0338a290f1e342c54382a505aa02943a58cdf164e25a20f2c3390d3e1aa42e185c512d216ec2c68d0282cf22344848339050e21d44398c9115c61da45ef86a912060c7c19084c509aa135c2e185c50e361ce4265896880bf233c48483390d3e0a1c02f81e510ce21846488b070f5e2aec18f8321110e2c040978a290ee61e2c0b38d0b16ee0b9c1528941013a1de20f2c8cf111a2424258896483c329a4150405f92c61a7c366887315c6017a0dfc7070d1d059e50c829f02d2086c0c740a386de257c3b2897106de257c1b480a302cd05b62c1896882cf0dbc4af836906720a1c4b1805f10ce324415080a918ca2502051c2d505ce018e630894080bf2f7c2628964800705b40c740018e261d440f080a3037e059c00082d7049900060f381e500020ce434f828700be0f640f2800100061e64031400397be135c34f890309aa1ce43c78339098a0a1c3d78abb15d20c7c443800280c707945f48bde80bf1a7c031805f00ca13bc67541e58002079c0f240018d0e0a1c00082b50c89079e464869f124a079c49487071539079e2bf86050cee23520f2c3390d3e0a1c28281e503ce0f66433886119222edc3d78abb150e316418f8321110e060409782070f1e019c01182c10c85079e34f87b311ba12c20f2c69f09de2c0405e87b282cf028c0df81e508221b1c1b8836f0d0e0ce434f82870a0a1914321816707b2219c434886119222f9c3d78abb02a2330c5438c5908b6079c2e58c1f09de113a22dc37106e61a7c58f873d0fee12ba1ecc36f17be13141ec441186de0936171824c83cb0dbc0f2424d863a09321ecc76513250c763838a9e849b1c1c67441e58eca26420dfc0a310f624c445a88f5138621b419c869f050e06fc19c869f050e2f7c35484d509ae2aa439c8a47105e174c43887990f5e2aec18f83210d962c04097824d145106fe433886119221ebc55d8a8718b20792051c3390d3e0a1c54980a30d9a21d4439887719222b8c3b48be71a8a2f7c3548903063e0c842e585c5020a0f640df831c87b31a7c02c805b00ba059c492870718822a74644431d99220a1c19c8a87030204146a285050e72291c3c787e9040e0194306826d15c215d4068c4790ca9028e1b7816715260dbc321841101461a7c4308abb0d92182c143833910ce32446a28bff06e20dcc51483d9031616142e284ad0a7d028e34f886115761b24305886917ce0344171837106e60ce40df85850b8a116c05180850106195a051c86717fe16140c5853f0a5a312c6488287054a351443087670f5e28a4051874f0f7a0c7441a842d1969116e3838cfe81472ffc2c2818b0a7e14b46258c91050e0a946a28a290f9a337c0518cf9008a0f92209c5310e95104634f83390d5217141ecc0d1037f0b8c34f8707193503461b8836f06e60ce434f82870c8619140b380d110ce218464887af0ece2aec54382a118b21b240c0860b14521e2c1038323020202445238cc10e22131c20841678eca2442068c69f06721aa42e58bdf1206) (ReplayFast.packedGroup 6 0x1f1c5198365114e210418386fb0d76048415648a78f8e06f4445ccf311cd06f6004888a82df05bc0de482587c60f84412489f836209242b0488b8e02292a3e5c2f706fe30d20dfc2f705a1006606382cc801f0e2c3a74009801206fc42088d1094e222c0078019094633c445341bf91a21f2c0df88a68f97003c252888b06021f2a0dfc1bf05f6003a44bc5ad151908161028a86912718ac66948858c4e1b7243fc6e70db9216e37c868a901713c436640a78682029c15347e5890e19ca3efc6e70dbd1f2e62c800e8f771bbc34647218df61a32094c12702521b3232fc6e30cbe1b7a37bc2f90cd3031459a455384c60752258c1610789117e0ad85208853131434c86aa876b1bdc58640cd89462102047c20f066101ee3ba818e809f11542af404d830e33da00fc8670d5500763668b011019003e44b8009003a01ec461808f001e22ec386880b050a007c421834d0df60134574889f019a1f7c400869d01521a3c1da83110e921f943cc82a3031622ca026c08f0012007c421834d001e22ec37d86bb009a013c26f401f8012314c00788bb00f6230c004801f0032117c45584291002129445384b1081233441fa8bcc896300242d585991799117e00f8019003a16942a98ae1081a1a2c334845e88530c4c00480cd01ea003422f81df189d03d638280e58b561a5200dc3350d51003e047801b003a003c44983470561003e047889700f6230c00480e50fca03d445584b11086007c00e800f115e163c2a7400f85b61c84344884f146e2aec42b8a6510a22b8c34b8285110a007c004800f003a06cc15f8375102e15442e185d70d4e1aa40068341067e181453486c90aca10a44174721803e00742ba854e896300243f280f51156332439040f5862e002407a8843069a12c43db818b0b0e0b6c142868910a2215c58a8b1715e60a8c14f8109068a0114111822b03ea29ac625852d0f961cac01980a907c912c6004818b0b0e0b6c142887f001e1a244288b1705460a7c2588a6b0a5e14b438780a518a512c608480091086221400785c304560d143dd87390b8e22dc203c6ff0d7103d60c5858705b60a1418b8885001e1a5c3448851109e216c58a8ae3162e2aec51b87cd05460a7c1a0873b17221d7c09984b1013e03d4203413386ee0b0409986cc8e77173c625842d0d4d12c639d84b0919b024407a44b18d2e0b6c51388b7001212c467988a68963222c0b0870909611cee16d818b050a161c3448851162e2f541514407850a21fc0078c1b0a0e14b438780b7013e1cea072c07b1186039420388968a9b0cfc46644078012101c006854d0b3a16a45f4454d85b6007c00c8009003a1034204847307ea1ffc0ef86050afa22ac2a68a68880f00242d78c9b061e200400f801909523302072c0091086039420388009137139c34e86cd096a0da4075832a8f730d1438d87b8880f129c44f40e5912e0b6c004830f113600340728b730d110396187801b0032101c072489b811e0d3400c8009003a0a0464d889b03f2165c1c081da91371bfc5b14407909e28dc047834d112e0b6c142804d016a0b041b4832b01db050407d408f80f6226c047840701d912c600f801b003223cc07040ed8962222c46180091082210c677880b11a2128c45381610e02006c00c80e901c20c3c076801f003223ce2478ccf080923460048c528963227c00484a71081101e004808f108601ec4618897080e229c25884a518a512c6004808f10861bec666440791361a7c1b7828d001233bc4058ae90df60ed460d87a5057e06ac34783110fca2a240d987fe876b002437d8817171a22ac2958bab115d033618984b0811f226c03d8897080e023c44980cd19da22ea066c89700f6023c44988c311e61a8c066412b89aa1a9a066c01f0036002400e80cd109e1a242ba82af06061f942a785871155033634f8abb11f6138c026801b009e007427082af056223441da8522811f230c34f836f051a221443f800f06722ba404782a10f32324455d8a370f5e219c3c288fb16020b046398321186e2f7c35481330e7a10c40828b90811f0ce434f836f051a221443f8bd517be2e1c4338861176e2aec3d782c116020c8404780cd02562f725eac009092a314a258c01b003212c2574c01b00320b5416c8cda880f01ec461889b0d3e225c1b78009114e101c4058b710fbd101e00d8009003a33b41578841060a12a4400407b95d201ec20343a1855e0e8415844078012101c5ea884119f21bd467a4cf9880e1b725eac6ef0db92ba620388970db60024574880b0dde1bcc420800d11e62dcc3448851109e2b8c58b8769146e2f543714cf5914e0024679c4a318a52f5600486e910861bd44538285110a0064007801d06d20e141d583af057e0b0444d81ab06721a6c5ef8bcb03f20c8426884bf0fca04ac67a4ae98036007415782b111a20e84370440795d2101c449838f0a02234436f43438e361ee41a148d18036007415783b70561101e44b800915d233cc420838f00ee007c027801d05b61d3c28086df0dd21bcc421800d07fe101c344885115c61f7c4688699144e2f543534407803e00642ba857d080e22ba5b9c575003e00742c18b7299e70e3c3778c0e99db006c00e8cec964f1a243a4884e95d32c9c5744af583660b7c57a888099df006c00e835d056123ce16a82db11e6224a676c307055d)) (q (ReplayFast.packedGroup 6 0x13fc31686da9a0b18bc36e4d0384ce18e2421c0490016210a67ec409081610ec1e04cf7828e0faa67ac037040133be01b81fe99b309945cd4cd3894a25125cdc04917353226024850100162dcc0168c3780560b4a619c4ab0d4d130e35084c280030774000405f8d86017a020c295008118de024811300ad18d631a80790c6d0006361800097eb1a7c6944825802a209257ac58115e9017e14a805e97e31a6c61b4b718d362dc2020c6c3008129ae1728a6a979722b46444bc58d362f2a5bdc58516f5240e34d890289831a84260493f8d3624fa42ac57b10a9192e042864a895b1a742564677804e19da47dc69f11f52f0634f8c32977f189c2b94175843e05d25dac25d19b122be0bc88ae8fff012400587fe96cb2d945d4c049001622fa592c04916492e6e005802c97270d3435d4a99851a0b0a49bc2ef07160b2a493c36f1679248e0cb8a7692371bbc58c47c7813e0a8a043cc4f010d0aa60bb857081130e541654069818a0bcc167404b8b3e2a62024c91b0096248c5e08069124e012404481970f8d022648d804b124602241548bb5055d0aa6034892705521dc2044c91b0096248c5da82aa80930224024893680371a6c19c801a959b02a416c82a08093012c491891b00922ea2542c4eb169924fe19c86a8920f089c11181ec8d1b163c2b6408b83562b32034c069127e022c377868c862b0c545a4404986260122346c08b0d1a241c189868f0115299e0bc81a292771cac01981f2926703145a04917842216ea489c1c3059522ce2e288b29217185c3798693870a1b72185c30b0d251a360258b93124512460bb8a7682e70a1416140e587162dfa046c6110f0a093c5de408b926e02260258bf5124501a648d806902e501b65508a9f019101a6034891a80d71c145864069977e01ac034806d011a2f1449d8491121e0394499857701120b5417d83110626244c485890703660a140c58a8481130394361806d00d601a45e2893b0922243c37d808b01120f3c1a689170d1a16c402f40e580da01ac0348bc51276124448786fb1736023407282d505f60c44489890b19a60a142bd8a6717792f16046804b124601ac034806d03be13344998705178a0b5418382fb06220c4c48789131216241c142818b19a615ec542cba7150a2ef25e2c697011602241e683cf06d20ccc441cbd30d950236046808b0c061814499870511052f0e2668c04977b14ac2b04b93894a246a518c177034524ae2e48b90918f16642b648838b5619ea418c20103fe05dc0d346cf972605f2211c5d90d6d05ce49b804b19e9021e30686548097012c48d407d8992131c523404b884633dc49d8bbd127e1a5c025808d0112021c035806900da05cc3838709126e24cc5f8852119e2138c48f8bc31226131403e8a310fda1fc455d88670d9233bc3018605124e34b4495407d8d2e231c03e806b00d2220c03682d5060a1a244878851109e0a1457187b1157628dc09986ab0a9a12cc36486cf068220c2518c08d0112021c07480e7013a127c5e28498884733dc49d8bbd127e1a5c025808d0112021c035806900da135467e86a710ce21845838abb0ece05cc3838709126e24cc5f8852119e2138c48f8bc312261b34211868911f60da407582d5122e28c40244cfd99ee24ec2e589330e1205ca67dc4d70d5501260448087009230d605980e8977b02340448bf109ee14825d6c60d06ea1e12497c2f718691c0e0cb82b08ddb18443c2404b99ee24ec046808900d601a4036804b17e22eb449b81730a421bb438184e3127e24cc48f8697098a2ef4495863d0c0a1b2420c887315c61a9c49785c30b7133be67b893b0d2e2fc4044806b00d201b457c8933123e17146774cf390a21a5c6794cf981620ac267bc70102e5286e2c88a1a99eb128c4914ced8b8a33b429e4cf395c633be26286a699db297c43486a699b70b5c4264cd38116021c0d581b312160c442d681fe8d9f0dd430686ce99a30bbc1564ccf850219d2666c3530651332616785530599330610885be99270abc155811f19250d46155834f869e0d4402b4c9b855e0aac2a5854f023e110c649c23f00ad31f631786e298b3083c19482670b75313e123883698571a9c35585cb067a2e42614c4450246015a1abc35709ba29ec52883550d710d5e35d86b706ae2942611c8f306ca1aea5f4cbff192221b42a04be1891e147a5eac38f0dbd2f363748b8d8c66324a576c6ef15d92dce489800b108d2d8e37f8b43850219f257cc48f0e1214a2540c017002a150a444c889120a1ce2400c90700162002004c00915012aa60048aa88997002426545f3801217ca558c00915612ba60048c7c90fb002443e4ac980122f82517c009145d2a360048af880e300240384a2d801228b2037c00900dd00ae004802a80e70024039402d801200b2017c009005d22fe00488be907f002441f45ed801217b253dc009185117e600485f88bbb00242ee4a778012308a2ffc0090bfd29460048b42909700244254a4f80122b22525c00914f5015e00480569467002452748f3801228ca468c00914a1230e0918117065922ce16b8a76886b10d420c48af845e084a445c009115d210645986fb10821c0444548b386ba22cc35c48bb822e03ea45bc2db050a30ac344464b889a192a459c8a7102d22be3018605117e1ffa455c2ad05620c2c0d148a78012) (q (ReplayFast.packedGroup 6 0xe7a40bc00b102d390e37d8aa09c831bec54f4e3f84fe388271ec34f056137e66fc8a0a9c7700ac01784a09c3b27bc5078a0d1c3a27e271cc99705c2253a71bc9f50c0a27fa6eac2871ba938d61d8851e9c6726cc507805f131138c66c982b09c5f26cc4c48287064138b64da8a1100be262a552c751136d226655288989a5334a44bc4e2b93460b6c4c64e2985b6266a713c705154138963a88e23934a128c4d44e218dfe19e2511ca231405387e47186a89ad735ac4d44e1d83be281a70dc9c71c33128c4f24e17937a385625189da9c27082c0be4e1191c6280a6fdcdf71bf5383e477869f1369383625389469c17099c12f85ba9bf737ec5084e098e1219e2703c39d0736002a702c7651c0a1d444db89ab135a077c4d84e058ea226d2587c287161d35d66ba89669c07364c700c2ef055537fe4f284a912b137f65bb86889bf71a5c501489f850a227a6fcc93d120225d44f989fd131a22cc4d14c0d981a27aa6fbc697140937d61a686be9be70aac1588309016132fe25189e08f671ecc3a48375197d37c60a38141066137be4fd84c5139d37b6029805506cd37ae3848d5a974b15e45de8ab995721a221b6c36b06da28a2425c701174a212a419c4f909ea002c41941e78e12079a6f4c43b088214a26f3c2771bcb0e1c1e64de38502165c0ff436386c617c435c4de180ae364c6cc4d45832235126efc4371981377614987489bb7189c3714dcb838a372a6ecc627165536d606184ca991316442b64c0b81de302a61bc50109fe2e6a36bc9670b122782319cdcf09fe18cc36b86d3191207441698c37093e2962319cdcf09fe140431986dd07362ea2319cdcf0a0218cc3138db5102d373e6ec8ddb0dc6373c618cc31005a0b4a6edc39b073a1b546da80731751376636f86db073a373c6ebc3eb0941375619c893f170a0c826e9c0c5094231e436d839d07d52a9e55386bb06c217ca168c0c505f20b4243fc62510fd374613b81f89b9f031c6d34dcd99b215c26e5c5910ae137262b9861f0c42002a6e3c0c707120b4a6e2c37f0655370e0e482f70b2e3706640892e9b7f096433c4dbd87122c94177838709960b3a6ddc3f7001600ba6dcc62b0c52132a3bac7750e6936de063839d186201ba6dac1cf001618c43994db38b1225aa6d8c121016136be01c840a9b5b18b43714dab94ee02c402881a29b532b8c5304235846a0a0a6d3c6310c66132a6d2c3950dc5368e187816101c52ca6594850c9b43095c1414c83888a1bec64183cb023a015c6cfc2330651320e22282391906015a6cec2f91669366e60a86dd0c46132a6ccc0af0559365e03480c518c21f3c5ac8b249b2b131425b4d9386b60d6402b4d918b82217c5da40e5839203926c7c58914d136360c882aa95df1aec35b85ef155101f63508851109e2b8c55d888700fa2bbc30584ef0d912bbe1b989030d422bbc39e8c2a80fb213c55d888710a22b8c48186a10d9a2c04278873d145201f4615420d841a002a6c5c3a50db214926c4c6db0dba052c27d838d0015361e31986dc9b0b0d2c1a4805696cb163c5b243578dfa0d5a6c1c6310dc611ac2b94d8186fe0b2a559c8d9156535fe6bf89690b0227a26bfc5790b0e25aa614c9f10b0e25ca024c04918510d46024835098470124611435780920d5a64dc04919351ff602487fc837b01240de400980920022554c049155117ce02485f28e5b01243964ab180922ac2574c04915d121f6024887c959301245644a2f809228ba546c049151928b60248a2c8017012400545ed809217b253dc04914f517e602485f88bbb01242ee45ff809217fa528c04914a1212e024884a949f01245274a4b8092292a01cc04900710fae02483ea80af012402b4a33809228ca479c04911e5234602488d09afb08ac1a148bb865e0ca40a188ba9af714ac2bc853c9af30abc0c8802a9aef0bf46304d11847a0ac2649c0491a2128f6024819d147a153c2218c929aeb26540d989dc869f01241a74d73815e0c141564d15809223cc2dd4cf780923452640c049059e15c467b856c988b31143264b318296320258ecb311a35227e16b81b30af614ac0c585411032208c5418a370e3e2b2c5de8563057e0b0c44f81ed053e0a8c22b81310446042439e8b1c9ae309940e94bb197622ef26b7cd6914221a644ec4d698d2e1a744eb48a78092359c6b786b511e6045c6b4832f0422229a6b6c9d50d3a283a6b4c0491ace35bc47984dd1ad235b26b7c0491ad2359c35c836306a629ec6b6c9a51ada26a2109c5bf0b7209841094d6d894612944d9859b128d35ae25289469ad30d7402486a11ace2ba426e89cb1372128c4ea868f0d420c346504d678092308c35b4d65809217a43c3887c81f30c4407c4d6388ca106254ac59d152935862628c049abf15e44c14cef8b5e33ba6aec2e112ed356e0b08526919b12dc259812f1199356631186da9aaf16bc33e4d5584fe0f3a6a9c0490cea19cc13f848d14f6293c3604d5190e61e726a7c36f051a0b1a5e8c69717a1352e0ef89869a93012428b815f0bba19e2462c1c716fd040608088c49a8b07140fe4d4386de1b4660d88730da135062358b249a7f25e414689769a6f2b0c3534d299356062c4b04d19936217144d544cb8092132a601c52b180512ae25589bb098a272a68bc45d08660ffa689c14919b1343e1cd8d049a13) (ReplayFast.packedGroup 6 0x3d9e7b389be9eef122c33e47878bd61e1a7bac05300a217f2525c19702f90d46028819f14950d3e1a78351055a067c0578056846308c410a4f738e562e44019818703e93dc61cc86de9edf0fb42014f6d8d9a1b241b4860315193dae1428d369ed30f3c12c83c89ceb39d44d04f679df627227b2c69b0d3e28425ecc69f051a2f627b1c2ab033e3ad2682c38d1a093d8618980f49ebf02f447d4f5d8c4a1b72759c5d71c153aa621f83fe833709f40cd8cf49cdb05642914d7387d2015a6b2c6570aae194a226c459089a194a33fc48f0cfd30ae2e4818d14fd2ea64818c2a96fb141402046b58d6a1cfa597c5a11ac92bbe1ad8d728dfb189c4428b2f0db614045d443638dfa0d8c53d8aee90971c044258b7d149d2ea659285731752097c2e08e0b0872358a662c8d5198930ae34d8c2a963b15ec58e4d8b85de39b2122c577048935260418eb299070e0475446d58daa362a35ac6b5190502362bc808c80030a5400041b58a6606d228cc5191a9106c62bd81b095ab1a7456a4d9785e6365a6cac6991b29354e3848d5280370a1c00d4f2789fa3c9a71fc5f11c7d39c61438e70961f1a6c5874d898dea36226f3c2f71bcd374e27b8dd28e5b1c043964f1f8de63c7a7adc2ef16cd20ce27b88328e4f1c043934e0f8d86383a024c23f00912b0e14384cd0d362b0c5ef4cf5861e33d27acc5df0a9506d630481b50ac13d5e3038a289eab02444024f53894a254a7a8cc9b033a08040fe827703b50bc60ce82f09937065c64d4f4f894a26a27a6c70718713d2e377868a919326f44bd89c31192258a782c9e513b6277478289e69df73bec4de4f498cfa096c31f4f47822602c27a2c445087a19f27a1c75113593d0611e82aa9e7f098c0ed4f3d941218145084f3b93da18144f94d1980ee346279cc4450c01336e2e28cda9cf739ec4f94f3780160032622cc450d4d3a5e74b89b69e6b03fc02b4e979d2e26c2799c177005939ae73589a49e630b5c4c44f1781563c5a797c38d071e324a76cc11500ad10b62168ed89e5b260429589829e5701dc03a86389e531bd45b64f278dea2f52792c53107cd3c8e18181910565210e1c6838f10853c8613e83c49bab1a6c6ea4f1f8c4a0e343704f1d934a3abc59e89909d7f1a6c75f4cdb851a0ce466d487185ca21c278dc39b0db93c660af8524848b29945f38609177a09143274f17814a209278ac4a713913c3678689509e233c444a484a312993c4e25389c09e2312a4787c4a713753c3625389be9e1709740bd81da9e1323cc35f4f078946270a77fceff13853c160ef89e09e0733ec4de4f01894e25426e8c1c11ba13bfe253895482fb08440be4efd8232046c1564efb9386077c4e34ef993923bde253895a9bbb37743874ef583562e9209fc14b027d352613d861b1a913bce17b81bf922606fa778c28106061c246c983c69ddf13442e78c049ddb2ef412786ca8677174419d879a9dd71f345c84ee98e122c6a773c30f02c20f3a772c6030f093b8e58b84970545289617782ca90ab21542e88a2517853b8637b89788abf12a4482444b8896157a23dc7e708f53b7e30d827b070235241e54249937e128c4ee424784921e14123824f03d93b7617783f11cdb36f47364edb9232128c49041b1836218445de4ed9886214f276bc4a712b13b565718b150b9e35ec2168c049da7009c01285629da3129c4a14cfb894e253a533c34119f508be1178a669d9f0f8c2e7853c9d9b1c24765c16115a10f963e983e49d9336f41664ec793621e744ce4ec592da266c56b89f49d87135c26a8b909d8325ec16d89909773042c5dc4ebf86720a1c18f4ebd85ca0ba44a140bf836202fa75dc96105be263a6cfc3491b3d3ae631186788903120433c42eb85d61b2a75bc51f077a148275ac3051bc13a9e1c08ea69d671cf43c882729d630cac197825f0429147628e83ca9d5f258c0d989909d5b36141964eab930a312c4b64ea9865209541e34ea784f60f2a752c97b0316258a714ce2913093a8e0e98e9a9d43118423786789d3f1bcc36e4e9d9c6e1b2272ec6250de6397274dc46b08de15ca72fce5f12e53a4e74989c29cff08441984e139c26002a31ec5b91cfe18f274cc28d13353a5e0ef89aa83a307441654e958c0a1592749ca09099a2782748c2b105560c340584e8f91de1aaa746c0c109953a2e4d8805f130d3a263a889a89cf339e43644e87841a05f20dfc02b005a06fa178c2f105553a1611b83669d070c7c09680f6844b1954112864c900b0c8c40283209ce31a6c7384c95822a32520e5c1cb05a53a06146899e917f2ea452c88be83c307843444e7f8b7209842df4e7d85b60b9c4a24e7b93561e744cb4e799cee18144ce88fb136139de4d688fb1331346603a863c8d5f1abc355869b1a3139d64cb81df133939ce4c884a3132939c619c83229cdf06cc5d24d3f982634fa736c2cd059600ac0e584ca9cd70dbc4c84e698316257a733c16115f139961b7899a9cc7278c4ab84a5138939864da836f1341397e0c5898a9cbb09ec33c4e5b860e0ab2120c25f04b2090272cc9c11caf129c4a94e55932e0b6c4c04e5393be394625189c09c9f26cc5ef898894730b7c51c4ca793ce329c4e44e4d8c0615ca725c12102460ac2722c0771c8939264d289c900be25ea6adc6f51ab5391e705839e9b7f099c6df4e4580f2)))) (q (q (ReplayFast.packedGroup 6 0xe7400543538d7613745744233860e2b1a039c6fb06a61ae435d84450bea22ec11980571d2204840bc88aa80e301cc038806f0015222e58883fe90a72aec3b3889a8beb0d4c35c86bb153617cc2fa81171c96065c75848478dde20ce6828d0900160e3c60748178b8a2982400c2a3053e042411587b88fff2d3430784550ac91fe62ef8d3a801b00341aa421d896e10943534207864a2f0410e82068997123c2d7840a80530a042d78c4c801b234450d400b8016314c00680291e6e0f64005800d1c76305c2814029801a00a42658853094a0c4c40044cb8052002c006891f1c76138c5cd883311161a745708c4105f6243c5b982850d922a242d288750ffe32b43fc4029801a1a3c383800b001a38ec5fe8502801b2b7c00580290996324c40b800d1c76138c629891f0946129c42988011066222c34e8abd05aa2da240bcc9315be002c01780291f56314c25188531c7616842d78a2d123e138c41983c1075233dc34e80530996002c5cd8817157a0b5416f82cf108d28b62478404902f180c51688169f57324c005802f00523fc256fc00b005e00a42ba8ff50ffe2b7c649857d1fe52b7e2ba800b005e00a456f83ff08163eac71d4adf801600bc2ba80290816123c2658adf0a0612827fac575001600bc5cd85709fe73cdc7f8c40b091e314c251885290531bfc4144fef87ea33f27f6c235078935c66b885709fd300dc32d865d081a151c67a440786ba17a42034fc38882392c26f4f218e0e295a573cae70d113a6634c89929be726644d1860509ce1a743644de386662f4a6d6ca1109ce275a6c6c4e713a129ce5398a109af313144e04d739ade284479e86c89a8b1a5c60286ab084a040c6be4b5f8df6295a599c9b1135621244d64a238d3a2742495c5c71255286e35d85e714f5239e4d189fd036605ca420c19f00ad1b3e0e48a948d5f062c2c285c510f511f625589d713ca12f44e343558d721adc1aa8a7a8803066c6b943eb9666286c1c483ea842f00dc140830f1bc63ccc67a40cd861e00dc7e181fe805b085c1878037160a055c0168401019a38ea200c02d042e2d5a016c401042e00dc5b5802d162216a42d7859d0b6213fc70e8e991ecd00b610b8b0502ae00dc18780cd005e00dc1878217160a055c01680cd83223744005402d806e0c3c10b8b6b18a6239c0168a9500d211f42d880cc88fb3d4467e44019af23fa442042179af2085c7f4802a87f3111426f42179446085c061830f006e0fe406180c5061e00ac0c88dd10e8e0e7a1fcc38d099634241d38d8d0055085e5118d7916be16c46a285a9018616bc2ba830f006e3034015847d032210041fc83a90782374402a84cb1b5a0e1427f82171ab611c46f9860306661abc41386cf13e936b67b38e1d0c6a11c427a8e989af30c3c057815d0271288e061830f006e288c23e46af95c61abc501447d805606446e884cb07e2101423e8d930555288e1878a2301ae35e2511cb5f0b520fe420085b11a8a031406185af061e00dc09c80af1e4200ac0c88dd10996288c7b38e1d1b5a3a662518f049b5b13d47f54a23952213fc6d68747181a288c7088a01135e386c2558e991a6d3fae2448405090a14827f4c19106ba37ca5afc0c3061e00dc015819119362d7c00583f119f9351618780370b3a35140154f219b263c8402b46af89561aba7f3c07900ea09dc0ff8b2507891f1e173828b0f8d3f962c785489fc7118c23785269fc30d7437d86b89553136c5544fdf934e24fc4be4fdd9366006c4c442c1956215440cf8197042610dc02b41279fa2128c50a4125824e04941604fdb833e152a7ecc3950dbd04ae2e5812a9d87189478d48c991922692748ce4b1d2118ce15a86329753240c7618ba89faf05ec0e94fd5836607ca7e1ccf502ee076a475c0f7064505b60b68a071f8627b20b6c8eb02da25c27e9c3f50ae53f464ee857d13c13f3e5df8a009f9b0f1c1e68d851b2608fc08d83669f9715f44fa4fc9828e1b8a7e3cd7f0d110bf61cd81ca84f30bf401b82789f8b24343b589089f87161c4b74fc192e617144b74fbf93e2346c4b94d11809234427dec9f1167627ea6aece7d1aba250a7c6c58f1f193cae79581430dc52c161878b049f77065c2a847f58fea1a227dcc22d07893ede4c588b713413ed61c6862f0dc13ece16b899e86130c2451e4e8587923a141e64fb19412160c4f84bf782ae2fda7d7cbff15f936ae2c28cec90df36ac437430d861a21925e9c69717a61b227d6c46b08de15aa118c23106613eae28a868a84c30974130856c88cb11a42328ba09f53099c31d4fa78df62e4a7d2c981050a265a7d1c57119b215aa7d0c60311053e7e7c789589f3b06cc3028bba9f37219c3544f998fa217b27cbc15f0a513e5634b86cd017a1e6a441c6971105069e11e81a69f2726ac4d689b71362077c4da411982320f3a7c8c69705d52b361428acc9f1f25444aa81df129d3e362a7823d0a913e2e4d18e7513313e261c286de9a97260c4c6898b1a9626027c3c3070d21180602980510c013e1645888f1125a29227c1c8a911d224945244f81888a17f27bfc31116912e9e16c8ba690370c4440d4f7d8df61ad45c9427984f2071c0ff4f5393823d4c4ef443b818e132a1ffc40b081210ec1ff4f7b850a2eea62bc2ff18ad3de611d81a896b703145ad4bbb97761b2a19ac3350d55) (ReplayFast.packedGroup 6 0x2f644d84b5d8626349c3b98d21130e307418a80c500d2318466483a716b934866908d2716960a541898ac7018a2cd47024cd7850a062c66b500d870a0f2234ac5990d292d1e5a3829e95f716641fa8b2b0ae2180c57d4b9f87ea2e7c03846b58d6a402e47f8a028d6b288c43e86e517260e1435a4a2394462812804c26303b1401e00580c309410c4627b86da856f0c4415b500586de2dc27cfc26700153c467cf895a9baf017c4a34d5989fe3562106c071041a3c426c4c62d0c5e002a45fc49b0a021b4c45f406d8dde01c4793874f09ee36240368dd695431bbc55047e18fc227226cdc4db149d05260a48d9a9ff33fe44dc4e6b9cd62722710c3b902ae186c7104cb5981a21f460d487f996a21fc761839ca0072584143895c90ff21fc27e87de90fb26bc35089d08d6f21f435b4fff8dde1a4a7e1c6df071e002a7d0c1610e120f3a3c3c5a10f0d39ee7618d2e9c1f01241e74d9f84f60e341e6406380c62574173894116ee367c4b087511bcb0e2c6324d9f92ba0b9c4a08b7705aa19a2196c69915c61ec435584b5066603ac1964d55888a01246cf406392ba0b9c4a08b7705aa018c3848d5518c136861e28da1045a0ca26d0c28304aa0ca2031c94102c225740318d55079a0f2411b8da1059635561c5837f12ea017c4b040639282058473380631843355453d4063928205846b88c210016121c73384bb12ba25cc03183c906d20e2c1bf897512c2383c5ef886115761b342718dea80c725cc4a081611ae2308400584871cce12ec199804900c60da41c583a312ea3e847044c21984225026aac35f1aa935c613d8de49a5f13f45b642c18bbe0b046974d679ae215aa608c0390ccd0fe635d83f90d712e8e1b28e7a91171bec1ae8ac91ffe2ba22f2cd091a1e304400541e98bca07a2333c88b07fe128403b80c88beb169c5d1411986ba2944333811905590b067e186be801317d42ef8d671536002409182c089fb13ec27e4c3f8bae30fa800c3c9079e09641414fff8242396a0f4c5df15361adc0918057047607a22f2c5e50d6e3fae53884410ff13f3e10185bc89fb13f40054fc99e6615a42a5461b8c32186c00548a3835606cc4d18301018a0b3a303c8a30d4d112e2bb86070896193278cc9f313fa268c4ba8ad985ae2b621efc71107be291a56cc2850f4e2b6452e4685851a1a1459e4f138b7611a42df47338c521cca788c5bb0b8210e420c4ec785ee2cd2047c391011d212618986908fc312f44ec41718a560f841f18017175e1a7459b860510921d2c76986c902e221cc3d884b50966026422887e09553359c55483529cf730bc35c4e3587320e5c0054dfb8c5e243a6e5c5d913a136c62738bd09b3f0cac6cf811700ad2e9e1428ba69b1737ec74e4d739ae627ea6b6cda10799058e77e81629a2308441974cf98c220dc43654cb9897e228c530477f8e123c6231dc5311835117e1c7838d00150f0627c845e85d70fd4731807105d60f042c781971246372c696854b05aa00e430185c3081611cc32d8eff14d2150e2c4849d9282129c4b143c187ea398c175807119f215d42ce8543078212845ac84e309f2002c45f8cd90c56099c30182d3151e3c421e0c3f51cc60bac0388cf90b3a00e424e83c1039e05ec2b480c900ee04ec7f584190b8239621e0c49d07ea398c175807119f216542a1859d007215d42b9863b0192362c1778483059610141e084851c6a3faa31dc603007201c4731807700ea031c09d8147028218ec5478feb1cfe0f0420284730efe1a244278abb1cf63b1c53485c5197225622a1c3f500e233e473184f7161635b42a1857285d701c47898b0b05d6344467c8fcf1adb073c2b48fc90191344669685439e4e369a175cf13161627544e280711ada283c2a1858f032e34b42b88b9f0a96180c0bd80c9133e170c3bf8df1141a26cc262836f05d5150e038854319f333f42b881c50071150e4f78a0f1e262c2c05a89d5138a255c03885950b3a281c4b885430ae62e840bd80c9133e37c416e89b316261dfc3d28a0d15c617146b045438b2a167401c8a070aea3c4c30185430efe28322a1c9ef141e35b44ea89c50b8a13146b08c4510ce11cc5ff840507ba0f04242854300a63adc0bf8cf88eff0d74380877f0d7236c46888a7a9e2713d427c800b117e18ac5004f119e26256c4a5869d1579398e7888e629d471c0436048939d46002a20bcdb90b72224c20b800a9ffb163c5df4fad847a068a5dfcfad1f45286e3138a1b177d3b1e7638a0a9cdf39bc4e645b58872358c2da4ffb89ce3d7a7fcc4e713753fde4f989db09ce27327faca8111513fce1c183289fe318a4315800a9f570e0c00541f783ee0f3a79bc05709be09f47734eb192b60b844d14191832201c2748c99d05c22552737c58313a516d62da856a9c9736141c183ca98cf319c2b94e3b8392165c22d4d3b8b86171439f8a1099ef272426289d88c43188430f800a995b06cc3ea4c938e02293c1e44c53941a2f4c5074c4d93e216144b94b8d8dea2e32607c9bd0b06270a5e0c22d05052e6e4fb899d1cde25ba5b4c2f318c12bee0d58bba95bf187467044cb806e132a544c17703a5286e5da85c0861316a4184491f84be382c2e085e11ac5243e28084ff001522ee011802502e6235a129c6c904a61b32455c30f15f5226e2ef86b70a9221f6220887c873b)) (q (ReplayFast.packedGroup 6 0x12944e04e0f9c1e166471b4e0f9eaa180c5028e0f180e0e344874f5593fe16947088599140638dc502806d13be16644fa85b112da16944f589d1102e219c5ff87a71236261279ecf3d13f52cce42b884f14ca2aec47b879d1665003637c800c959b0ce45664f1b8b1a152275cc6150b7508de1c582f902c23fbc1e48237050633a478d4e5d86ba394653782aa9bef02b40028f54946b1a7430584ef157917262e48a349b7713dc29141cd839a36ea6abc4fd1ec932d6252901898eb35e44e84c718c123d5a1cbc6dd0db60e5c27e41e982b6002a004c00903d12d6e0ad83c9079a0d641414b439686261c4c085c512f635844be4b4390ce2c1c4c0898712ba16143618b4313121a246fe875105aa3af40628b59204e31825a1c6c31a9634a43a8446d88da18fa567c28d1969238e2298a0100d6238a455c2f70db32d6c03842bb8576306a229c4531ca5173e38482810b9d114e2298e588b9f123c6ab4593899231d2229c9c102c2238c38485930b8631c422985751afe2d0c4558ccf08c6099c36c863e88a731c4271816111c61c242e186a320162744247860f140a114c430884f08521a2419982d5159e2fb2229c4c50b9e238c3518abb0ece1b243668253096a12cc301812d08a600a472e8bed206931c676688e28fcb121c75c461d850a2bc456645938c3a28042c988e28cc71bc460a84fd0db5187672988e3206e170c384861d050231c230ec6a32062266c3f28e5111c618745028df70cc625b45f685d313d5198e0ad88e30e12180c4278abb0f3a1b244d784e30a4e056c3848663091a392a728d03711c6170c72889df0e1240e624786728fcb238c2e190370fca394a81bc59511c540d62648ae7020612d22e7c5cf13d540ce27a84f9001540c6471902f8b2a2e7a75cc6f31d712d0e2ba8b431afd40a63a88ac68fcb1c2431087e5205140ae38484f509f240a6310800b04f619d250fca1f00e139764f585d11f0912066c983a309012fb672e902912da40ac50082df13362fb4816c0691d43073c0384beda05225b48158a0105be266c72e82d51c22170c5b480690aa605dc5f6806916d2154c0bb8dbd018a3a841d182aa9d433a845ab502b9cba3d8470850299c2225b44c282e514021c1415e5027870e0e240054dbd9b7a2da272ece5d1336254c4b682e91402389c7084e5d92da0b744a94b4d89fa1b82307cdeb1cba13f2027cb4d0c1e013a640cc81059504a60948152a04b0b6c811c28502653d3e0b0870911553a5e37c8baa958f2b1c2cc8e96856f2eac1fa87070cce0adc01c4e979092251c4d28ae11e9d35ae2e18b5c90cb0bec4324d298e0e2eaa563cac70b4a2b844d28d6b15ba2b1e694898f158e251c4d284a50eca26a2694cac7128e3a5c4db8b75135a26944d5852b056a3d3c62089791a7e1d243cc8ba71e4234a2563ce97158e26b274bc847135d2b1e1898ac7136a03d474b455d8d0615741614f518b523d427f7c16105f20f3243ecf9f037a21f27cfc8d9136919f656280390b323fba2f8c281091e16bc014867d0bb217a42f88a510bfe1dfc0af846f027f04fc7cf83ca9e5713e40618b0a949311e4329492f9daa023452443eb8b220fac49743df85160294151418599be14fc29e818507bd38be09781351c5d2e1649f8b851d7d0f9e1f384989d5b067c1f48eb49c1f1b9436e444b8a56112a6c5c6c31b15381e0a28f2a90bf189c42f491f8c5e247a67cc69f19f130ae2bb8c2a9b3b25244a5842912b135ce4b284c512c530de6b982cf00e20bf461b82cd16ae381a6b9c0c50ee2003c7314bb3943a1a242c0896e9087120c1f884028613177c80e8a0d1c36177c4e385d7203a283450489fb0afa178c55885e102be210c37a8d6f14223cf46b986cb094e21d44ac8b0717660c243444d738bbe271c76b85df14220da4558815f0bae17845d98e6117af361480b430993420b7c16d89730612262a5d9cbb3018a365c6ce80371c59210e0af89c7141227ec2be88431ade383c253895913f6210c79e8a1102be28242e18ead0a4614a4271847317ae35ca756c3690092045c09083cb07921cc41878e610506083c7564e0f9e7a28444e38a090afa170c36584a710ea21dc4ac8b0717ce1a24326864f05aa11cc1358e0f0ea9210e3a78d091085408637a8d2f9a1e34ba510c0371441407e6d68d72a03b206c00d501b8b4e2b8208dc97d00be269a088c11b0222344280cc31512a9006e2e185d71bae177c7b890150b4a1d443b88add0d160eac00d83b7202f30f403850158b4a2b827cec9651f3a273a00dc01b13513dc62d28f4a9ecb3dc40054dd78b4a3e1a6a6cdef137d29be1e78d4d0791006e7168a6f136e27244ad8975131a0b8c054801a94df39242528dd684db221c1368a6e91df3d9447789b49baf375c4a150138c0634b2808c1610a41403e16582571a5d286e22283c9078e047411c805690bf217c50d4db1815e3d6a6a6c25904693076504869913a52d7625f8db0862b274c54f83131a9a1bec504870713c212fc60e83131a4e27dc5ae899d17fa282c34e828511ea14ac18a896f05ae062c5a3833f183638162bd81b30f021e94413887303da04cc0d887ff1a9130761898bfd1416261c0168b5d133a349c4fb8771158e31044f68a0913c214ac2738bd91d2e2bbc60e822f068e0cbc7f980fa9a4305dc0eb4c1d8e8e) (q (ReplayFast.packedGroup 6 0x252423e86438502092e3848fee82eb025c4e2409f962e0a1c19c82a515c61a6c355810b127e10c40098c09012e29cc60d817505ce027c47c89ef191a3baa0bac69b050e306c571893f11c62c5c19c82a50d56042c21881690026302403d8a87012e29cc3b48295049627bc47489f3172a0b9472a821f17e2018c71d832313d2024429985310e2e1c643b187530f1e05d421480ac84972b8c34d83390d56042c49f8431002629cc3b482870f9a141c38d87390ec61d4c3c78df7100a1314321416980f60ce458b8c09012e281c173895505b6267414382a515c61a6c35186ab013a1de4749407b95c629cc04b807b11722a1c32089c517521e243af869b14ce283c5158339127e1da458b828700022e7415280a50c86306c0ba832080f728ac5718a870c8224fc2e2869b0a9a0ce4355876911d62c3c4e48001173a0414738824b02d201ec3c64b9d802a2b8c49f869b06722e743554b0f91d60054571893f0b8a1a6c19c86ab086215345398769162e0a1c5338ba90e721d7c3c487770496190c15082e5031e00140b48e828c872b8c34d8a67127e1da414380a5183603dc096864291d72b8c34d8339150e1aac49f84310a9a29cc3b48b17050e302415282e70026042c38d87390ec61d4c3c78df7014a306c32189d902eb0dc41b9817511d5190e75f8b0f0c8605d2515cae30d360ce404b8a870c821aac49f84310a9a29cc3b48b17050e10a42648a2b1392227438d87390ea61e3c0008ba318120a941738df697472b8c34d83390d56132449f8b9d886229cc1438acc95bb274c21489c284971a6c19c8287064239c41258d0a959b0c7460d4ab589ee1bd47da8ab4954b1bd43138310950f1dd45438aa5156b1bd46848f2700152a9619c869b15c62a92543c3390d362b8c5438aa598ea1aaa543c7750dea3412091c12308c61492541cd9f09f9225e1e38ded1f991dd63518ae3150d11a62de820317920c7a04bc09715062b8c49f806d182e2a942e289db1a7a273218ec2290eea000a04bca83063a2b8c19c86a313e6025c49f84690b8a225c5054aa593c234f44e94a8386720c7440d809700da2b8c34d86a308fa1aaa321c06101ed0c765718aa51a522c5c5718339050e2a0c32189b9139a2a94383831d12962b340a8899318ae2592552c6a3150f11f45ef464395062c5c571869b06720a5418b8aa5137a2ad42cf8643132240144dd8f4d12920b6454389c102fe30fa55ac6c30d461aac724901b08f92a96571833908512a0e5718339150626fc21489ce95071a6c1438b8894e724645718bdf119b131448e45379efe2422001c5370005228e2648ae6911709ec38481611f420f340248dbe90d7015402884e08fc3291c212842f119a12622a9c0690aa631823e2cf7f012d1ee604b897505ca283a381c70300e11a061e984148cfb2ad432b460987de114422a84b28c0f14bc148c2910e9117260c5858905ca1ee42e48223191a3dca234cd6f14e61aac508445783a23a34166423b8476047c02b4421894a3c42049cc41012506260ef85c51bde3012049c37b012e3e1c2ba859908ae35bc7b38f0508fa0f440498cb5052a062449289cd13d225a447488a90c0a2f4c364833310ea21cc43b8e5b0fe22ebc57187b117ce02740d6812b096a12cc6a384991a8a0f4c605418983be17144b589cf115a24a44768101980a181c4308767096a171460288611576219c3f886c90d9a094c305812d14521ef4080842107c21052080cdab0932024466f4093917a25cc4f88a0913ae27ec79e901f0a5621d4439887717fe1fc45d7874b02e21ec45f38fbf1f7a06b424c84b5096632bc0c483d708a2024c08043d19e0a3fdc1e884e71b5a077c4e7445786ba1bec4458ba307f10dee62a870706f62b747a943d193a6139c4f0437b9bae0dea1c9cc9b00e10dee2d2830d8036053a05ec0bd1ac10a4e24483e90819060e79586291b99053e2a5885d030504de37d8c54812f025c2d28a05026e152c2a483e9029e21741c941838a920fa41c9414f812e169409b854907d2152c0cf8eb508d2329a09bc0970036281204bc13708d227cc4ba8097131a053c5088aa5076a282c09b8097131a27cc7218f7d1a760da478c414f93ce27644fe818b0132282c7b08ca68133026440b41378b3211a45d583f50e0a349c4328c10812f025c186867c812f025c23489f3046601ac50589fd142217142958d6f14e634da04bc97508d2279c4f9823300d6228c4ad8a0b142217144fe8681026e025c4138ae30fc21a9a09bc233142201ac5058b1913fa27cc23489e712ea06ac0d989a3184e27645ce881702fe02667d78866812f27cc29589750af6158c5de84570c121a04508852b13ce24f4460890113b229cc40b8dab10ce21ac1e88bff07de2bf43eb87db03061c443e2871d0526026404b828f06f6053c2748136914701ac5058233142217144fe852b0af6230448088a31ade336c4e487e118662a0c3a48dab10ce158c5de83e117fe115c57e83ef02fe060c3eb870d0e220a4c5634cdb8b8a218453089d88d17056c72544698e0e11a4620898c8287050c07d44698d1616ac50281bd0eca268c505901513e634a44fe89751422336c5088295202a37e21c9c5bb0b7e11a420c439186520e4c1c8800a839b01c42b581cd0ad91eee18387ba9c1f383c4248f5513be383c5704f5592a6) (ReplayFast.packedGroup 6 0x6962538918830700f402e803f00b600ec02c8f8482d310c46cb8920812f05a404b8f87126a3b6c17583f503062caa04bc3211272020c02e805b00b200fc01d8085007a069449880971f0617142c28657121a0694498803d007e016402d805d0076025c7c1818b0b0a05a4041807f107a1e0c3b581ef05aa0b5c0d58c811221025e0d28931121a05a40d48097126a0b942c488810776215c0d58be7043e15b204bc1a51262025c190893902d2020c04282610a96180c2e1891d0ca620ec5718a6115c224821ddc08300fe0b944474261812e05a42a585b50b8106a60b48261035215b2130c09702d20eea0d4c17b00e1069604b81a5196e24920d2c567035224340b481dd08b609840bd81d3064224e40b4845b035606943c08a73122a2bcc42b837f1b8a0c8c49a82fb0e0a2cd42e9cc9501d9159e04b890d00ba016c02c803f007600f465b8f8302d20c8449c833308b606ac0d2878115c62474214891886470b942e941eb869628ca0d4c1690c2a29d42da85ba834b062c041807f03d60b9417189351ec2241204bc90d03ba017402d8059007e00ec01e817f10ba159c7c181a503523de40bb823d012e3ae44984097864224e40b48083010a17142c28323126a15b461686030c561944005883b012e3fcc48a46458bae3ae22b3c1dd10ba05a42b38645155624c2322c90d03ba21742b3817f064224e40b48083010a0c8c49a8f1b18fe170c2b68c2d0c06189c31587c50016194c41d8ae3012e1e6c48a83331fe5159e2a385bb0b7e18a421a432385ca16242b38880864305a4190892511361bec19189348c871a242b3caaf04a10c8e3938eda864305a419089350e4206f41898919124212944824321864224c42c2853503ba020c04283230ace1a2442b8be715e6195c7e285c31515159e17482df05ca2414488890d1b620d7457443238a6a0774380832305aa0ba416f82e5120a24444868db106ba23cc78482ab045e137c21b85be86470c84498858502d2020c03f868910ae2f9c57988d5011607ca190c1690dfe05d630a85d90b7219cc2198a4f105105a61908169126a06f41914169864205d416a858f03ba0ba416f82e5120a2444486835d15de0aac3e7822f1d4205a42b38d1486470c840ba8323121a190c488835d1fc21bec7ad83f90242308a321c2dd120a2bbc4798fe0864705d416b82e31222348c482432186463b6c190443189462462191c939007a00fc02c805b00ba00ec2c78f83064617142184323954a24f434b857501060214191886917ce195c218c59512610c8e35388cd123105d60ba83218b3224d210fc60311a905d610f885715e605d2125c0c71b71087e01e803f00b2016c02e803b0b1e174c7c141758aea09440bf808300fe07cc0d5858f03ba3f14399868712320bac25189211e563a1c03841698ae636e41674167989e09c2082c95b0f8a3c5450740f7813e0b940b340ad84fa015a04fc097150e000450780ad162e0ce414387b90542027c4ba8ca310e2005403d8a7315c61a6c49f8bb90d5502b605681dd0e2d02b6543807b0002282c04b8a0f0ed22c5c571869b06720a1c14a86ab178a04143ab89e706420b9c71583690c86256a000c07b000202b404f801514e62b8c34d8339127e1aac114843101ee34ac38b40f7812e01ec5038769162e1a6c19c86a3050e0a5418b80ff09a604143ab89e306420b54384816106d23a12000c0ad0ed22c5c571869b06720a1c14a86ab000205a42698a67020a1d5c10f832100c60da414080f7049626ea0b4c21f0e2d000603d80010646274a056c07b012e02b4503895500020c8c2538168815b02b43ba416995c624fc34d83390d5610c404f8229002a29cc58b828705ce31b425484d8815b027c04b8a730d360ce414381750e9a02b44ab8ae302fe062c4f78b1705c6191463681690ea61ab426389d48ea7170c2a54169831627bc47c801502fe013431d89f9196e2802056c0970e9a255c0b486a3052a0c5c4b880ad133e0b643a940ad8e120bdc056475386720a1c04b874d162e255c15080a913891d360b48b1715c61a6c19c86a3062e1aac10f874d0eae1c5a3a6c709052a0b5473e80ad00c51c5e34d828714e6027c00a8ae306721aac49f84311599087e04f8ae3127e08a434d83390d5610c400a807b14e62c5c38b41758a0a027c00a807b14e62c5c571869b067205d449f86ab086208a410f871790e20b943ab8b94843f087c4a58323813e00545d1421f813e2b8c49f82290d360ce43558431002a29cc58b828705ce129c6368ba309b105d604b81750b5e25c20bac097013e062c2d089ee82d31c24243816902ea025c03b809f002a01ec5398ae30d360ce449f86ab0b8610c411489d5099228045ca861b031619e4140897082eb15d4223809f15c624fc114869b06721aac218801514e62c5c35182871b3a0b9c2538c6d0d1223744dc8c1f17e905a6243870915c61a6c19c893f0d56170c25d867308de147a056c281204e225c2e7409f962e0a1c19c82a5002601ec5398ae30d3624fc35584310216027c29a8b95162e0a1c19c82a515c61a6c3558495015903de14a82e500c60b6c3a940ad962e0a1c19c82a50d361da4571893f043e0c8c0488bf1025a0da4355810b02d230243518295062e05d417282db05ce018c056874d0ebe03dc55987170ea726547a78e7c8e2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c34483210af2248449280290b9e3fa410f8904886301fc48482810306244402e805b00b200fc01d803d10a2213c58a809f157624341818ac103f63e0c0bf857914fe170c2298ccf0c06185c3ce893c882305a403f8909010602142be8a1d10a2215c04f8be7121a195c2e185c515ee249211bc23708220ccc5278361086108de37f86e9126208dc49e443180fe24245388431126216bc1408a511eed10c60c18911051a05a404180850afa287442888570ed22f9c32b88d50b86180c302893d123a24b43508468882301fc4848083010a104449e86e90d72170c218885717ce116c498857d0cad116e37485af050220fc5b7845f079510c60b48a1d0d1224c42bc85e9124910460c1891102d201fc484869f06de2afc49882810dfe20fc48c83cf094e0c3c48243bb833a0aaa1d0c5cf0be217bc527432180fe242414084a9120a0b2e1878cee846f05a40418085046d09866aa86b8846f18142be8ab7143903060b082f70b52316c01b8139033603041498057023e04847f3800b09062c448084183830601fc4848d770349060e01e803f00b2016c02e803b086224840b4836906fe0e2c8138915127a1a7c0c18bcb157e24c424384f51bd606920c1d02702d201fc4848083010a07246e1893103061a2442b8be711aa195c30185c318ce24b20c8c19114ed06960d2890482d305a476d41a98b462d120c1c07f1212160c2be892507d624a20b4c07f121205a448882db05c22434016890482d301fc48481a5120a053e01b8cf08293308457c409789c63b3203fc14f126a01fc174890505be24441728169121901fe02c805b007a017401d803f012e2f2c0a4892d0c06020c03f814f126a16040d4818312721a2442b8af303e606cc488823705de243407b891506fe09465468070846f08dc482805900b600f402e803b007e025c5e5808300fe053c49a85810352060c49c868910ae2bcc0f981b3122206ac42c875d0c8605fc0408d81122a03dc48682cb059e02d406a809d074108de02c805b007a017401d803f012e2f2c041807f029e24d42c081a9030624e4344885715e607cc0d9891103560be40348669121a03dc48a41498292016402d803d00ba00ec01f80971796053c49a85810352060c49c8689109e2aec3c28369010601fc42b8af303e606cc48881ab12320b4425389048353052402c805b007a017401d803f012e2f2c0a789350b020774498860511aa20f45838bb2830706a4486818306c624820c1c05900b600f402e803b007e025c5e5814f126a160439181a9121a0d7402c805b007a017401d803f012e2f2c041807f029e24d42c081f303662444128817f030507be1ae8e008353016402d803d00ba00ec01f80971796053c49a858103ba0a540f7885715e609447e281a902fe244437f814f126a3b6c0a78935034a24140a486c3012e03142f4848f0b422d646348f591e9107be0a7893500b2016c01e805d007600fc04b84111795052648c81491242053c6984149829224e40f78931127a2464373805900b600f402e803b007e025c5e5814f126a16040ee807f06c621fc425890d12222ddc7c18fc503660a140c587811dc62c7210fc1a5126905260a7893503de24c449e805900b600f402e803b007e025c5e5858102921a2416a82df05d2244448286f308622db449084fd02c235c20a4c93d029e24d40a4890d043e0b7c17489111266241210fc149121a215c579893d00b2016c01e805d007600fc04b8bcb029e24d42c0808300fe07cc0d581b3126e24420a4c85715e607bc498893d00b2016c01e805d007600fc04b8bcb029e24d42c0808300fe0b9407b81a903e6245448881ab072a0b4c37981491f1107be0a78935127a3b6c320814f126a077437a81ef05be0ba44888237120907be0a7893500b2016c01e805d007600fc04b8bcb0b02020c03f8a1d125a215c8108af3043d060e15582f30abd053e0a7893903de24f4372891d0306248402c805b007a017401d803f012e2f2c1da89310afe020c040808504c2180c7078c0709c6246425e88130b86310a15cca710b7109860a7893903de24f4372805900b600f402e803b007e025c5e583b5126215fc46a883d175e31547c1852b15ae2a8448841ef83ba07bc1bd892483df016402d803d00ba00ec01f80971796053c49c83b5126218142bf88d510722aec41e8baf17fe07742958b3715ae06ac48881ef121a017c3d389150b861cfa0f7c073106a24541b4869f0d95060e0a78939037a060a0a7c1ef0f060984035893100b2016c01e805d007600fc04b8bcb029e24f40ef87711249053e0a7891b121909860a7890d00b2016c01e805d007600fc04b8bcb00d624c42bf808300fe0b5417a821f83e606cc48841ef80d624c402c805b007a017401d803f012e2f2c2bf8083010a20f432a8e0f0c0a211c49e414f80d624c40f789250b4a016402d803d00ba00ec01f8097179615fc0a7817f043e20f43c181a91a02244210fc931010602143a98656829f01ac49881ef124a169414a805900b600f402e803b007e025c5e5857f03ba020c042821f0f0620f432b86550b86053c707421f857209420f7c05900b600f402e803b007e025c5e5857f010602140c585c515fa223432b41a980b2016c01e805d007600fc04b8bcb010601fc16b8fd4812f017402d8059007e00ec01e80971f09) (ReplayFast.packedGroup 6 0x9c0c1852b11e223a480e82570aca180c15e89010c0a2c8c47a42bd8dba1b6c705890e8307039c0f58ed3104e20b458a871f04ae0af416388cf0306290c1718c3911950b1e15e8ed3105a1eac07382c705aa0bfc45d42c781ce07ac34742bd81ce07ac469830b01ce234c769882d03d6233c15e8b2111ad0af60f580e70b36232c3d5871f004a008401182dd058607c4146817f058d095e41687ab0e3e039c0f580250042008c12b88d30bea233c15e81f102fe2c8446b82c3051a0b1e3868ac6857b07ac15e80e684af20b43d580e703d61a3c16a82fb1175039e47c81eb01ce240412b82c687fb2db41e9cec3121d095e478861704ad0b1e073890111ea15f416383d311961a2417084a911ae003c47243d381ce240447a857d058e0f4c4678bb305ca0b7c469893311ad0b1e0f580250046009c42b884f14ca28dc2b1856511e21a0c30185e50dba235c1b482c687a7039c48088f50afa07ac0128027006e0f4c42b8a651672159447888e90c0634242d486db0dba0c441ff891f121d0f4e1e988ab11ad0f4e34482db005a234a12bcd0908be1b72115c3471f12320c48740e781ce235c11588f507a60b6c16f82e111a6233c01688ca845708ac21880e711ae07ac2aa80250046123c12b85750b0215e446788e9006e0ff421282c5176e21d447885d7113619cc77288fc884b0da47a743fd91ae0b5416d8f5111a5095e0f580250046095c3d488571a9e236c34482d505b60b7c46988cf068e1e8212bc1eb004a00840138af314ca2ce42b288f111d2180c2eb86790ce609ac2d188cf05be07ca073c431045603145ac80e703971f3c00540e78456095c07380c507fa1a2442b8a6500e215b40e588f51d6623c21fec5750afa160447a8279119d095e474822b084a10c4073c2d5018a07ac5ac825702b213e4073852707fa128212bc1eb0016409c16882571fdd14de27c8e6c884b009c01287d48457232c25388dc83d70094011822b11f2159c469854f0b5a23a429b87010dea23f448086970c0a15b4212882d14ca0b543d588770d960da40f588cf033a196446d8d4f11ae2da453b41eb85d20b7c0f545ad845623e4218854f0e021bd447e81df120110c621888e48b4b0c0c1dd85a3033a364c2f58c868b0b128c47245678ace240437a85368acf08ac47c856705aa0b9c16d82e51196235c36c88ce8adb0094013857d1d29159e212854f91ea1c2429bc8e5045611a647c843189462372212c22b11f20f4e01280270afa18146868a1c845708ac15cc70511e908ae1e98901045623a40ef82b887a708ac4748025004e1b9403686eb11c223f447288f50aee205c4338baf167108ae115881b119e009401386fb11fa1a5c382870711ea2394302857f0aca299443b86c909ce238215cc6fb11f908ae377890083d7232c5b488d6838b00bc34c84bf14c21aac25984b5045610940818b948307060c47a88e90aea233c52187a705c617144658e4111f9060e2ba85ad119e290c171870519fd05d62c783f50ae23ccc2a7416987a62de2021c02f09de13c4344885115c63584214822b098a1ec43f7869914521ef40b480430212040c24c8681096d05a601787610f621fbc3f0415186321b32042c38d0de63d72041c9a5136a10a44d3408190fa01fe46c86a113ad01762ba85491425016e1088070807f17641da86ff1516262435c8a4f0dfe17641da848b165e27bc01f89710b5e2d8a01fc3b500b600fc507405b949e1bfc2ec8617057100fe0c5803f076a0d344d9828706661a7c3a48799053e3ecc527848b076a0d344d98287066627142ec8151054a255c04e8e210e6101662d78cce807f1bfc1da852b13f228042ca8174807b274c1da89d480771f8c20a402f805e24d403f8536805f00f401f805900b6017401d84311f0600bc2bc892907ea15d403f8a1f121100be01e803f00b2016c02e803b1f0a020c4988169007a00fc02c805b00ba00ec2188f830d12213c51b80810356060c488802f17962e943018085122a249c59e893d06d23a7a042c03d007e016402d805d007610c47c18169010206ac0178bcb174a180c0c18f0b010624c4344884f146e244403f8909010a0da479f82bf145e0a141a5890d065e044c7914085807a00fc02c805b00ba00ec2188f8302d202040d5802f17962e9430181831e1607ac040802f03063c2c194402f810624c403f89090b2e32c404081c5005d020e0b4803d007e016402d805d007610c47c1868910ae2f9c04180850cae17144968939037a3b6a218c081030605a402e805b00b200fc01d803d086224c42348567179615f44968a1d10ae2f9c46a86031e1616ea2b3c07f1212157c0404469810201fc48484691252157e0e2807088d3170c218893102d2020c042857d0cfa2872218c4311231116e428884f15c62aec3cd8b8f0f09114e32d852888633b6c03f89090b4602040c184a7120a19fc1fa8411850200a413280cc864301c40bb854a8597121c40e851e843f121c005408180fe24240408a95125106963788663182a188c6ab408182d2020c0408085043e24540d289310afa287442b885917ce205432a86030c0a24f448e83850dba1b8c37486f509c624e449084bf0a19069603f8909034a08de14082ca843f01fc48482371272104449885af043e10c43848eda843f01fc48482371272104449885af02d2)) (q (ReplayFast.packedGroup 6 0x8e401080ef0a06002c25083f907da0fd41d883c31a4201c40cb81791afe333413486890c062cca02ec42500b910f603c8e451fd9109601683051cba1ac416f85c304720d74077868716ce0aac057823d0be63ad45188443087e109421e83f508d215ca21ec17f14461a1c6bf8c0d0a221a241f6885110ae213c58a8a65157614fc47b8ff71d390176016823906ba0c1434386bf16ce0aac05784df00aa10f42208437084a12c431e89df01de00b4343805d0c7a1a245118857109e299455d851107da01c40cb88f71b1a3a72288c40305fe16ca258c35d005a0c140ba83f5146208bc2b985bf08d333a4218cfa90789109603c83f11512100c20280d916ae11bc17f83cf8ae616ca11cc35d060a1ba416383f90d72057411c430b8de60c1456d8385061632541acc15701f5095612a8bc0864b2364355430b868e403216fc35d15de3c22163c6ff055f2bbc1fc425790ea21cc5838ae30d123a3c61441f39ade276450889c9141627cc2628a2683c70c7c19281031a3905461b486c7194a0f12010c99304ae00bc73981e313423a6401080ef03e62b9c344884f157621443d88ae3112a0a5427184f7096612d44d181511a89095e4c98e7303c6268474c8305004203bc0f98ae706660584016825710d60abc6f5899d144e09044cb42af891e146c8004257800200bc0f98e7302c2078c4d08e9901de0c140108689112a2be42919011133a1bd42448a271346265c03e834f131d07ce0f189a1132613144c84021805a257c2ba85870041078e4c884a302922652077c25705be03bc73940218b12265c010899c81df095c16f89930616095c16f8991079e07cc384899d0292268416389a30d2e0c1401684c509de13c407789971f1617141fa8b0b1e561a9c038886910c22f9c55d81e30556065451885731b72266a0f1c02f00020f3c0f98709058e052412b82df1f162c2c1fa899d1342265c2e2858913460c140b08505005a364c1a38359083a122475d8521110e110438e84050fd6036423c82af0c9a28c472640ef800200bc12b82df03e61c244ce85890292268416389a30d2e141444a802d04820ccc6c983470d5610741f48ebb10ce21a44308175175e2f9c55d87af133233e4302871d00ce28a40d68d470fd61e3c523847901de19540f18bdb10090c2e12b82df132207cc384814913420b1c4d18993133a225418543cf84ae0b7c0f98709133a05244d082c713462254271899113260c2e2628101132e09041998d9317a60fa4302817513310906182830a820300bc00084c50d2e171408041f384ae0b7c1828161048207cc4ce424184ae19041e784e305be0b1c4d18305029226840b0802d04820ccc6c9834706b2122429484bb088a10dc5e986030c0a26644cd85bd176a3f4a120c23914de40041e4824102962dcc230886b0a510f3e0b0802d060a149c76584891b263942163c14902c200b418286f5079e13dc6ad82c70a450f3e37a816115063b2a11cc3cf04724002162c16103e707cc57c425f90d6400212bc02d12c6128c4b38161058a0ffc4ba8af902920c1412b85210912120c6c9825f1ec625a212fc96f12e6077c4b5896d1e562c2c6dc820c84af00b44b2895f12c6128c4b38161058a0ffc4ba814912e6138c12b802d12c6128c4b3814912e6058416283ff12ea25946b984e309f213d4005825f060a0f1412d820d12d9097e34c836904ce097c366887315c61ec435384b312da170c20785bc882f058418285230a6e1d5427a84890016364c7b443ff8dea36ea162c02d12c6128c4b3814902c20c140f982c512ea2a4437a82c790d612246c99000858b00b44af89630946259c0a489730d2e0c140f984bb12ca0b1c16288610d4e3f044b4830b85560bfe0cb8070858b00b44af89630946259c0a48973060a07cc4b78965058e21ac0b082c515760bfc75d802d029225cc34b830503e6058418586cb06d20f14141825b04aa17e44b6430b805a0c140f9896f0292180c302896b12da34b47958b0b1e72105c75a42ff9576257c3ce86030c0a25ac1fa85731e660aaa163c69709760ccc6c98347009210a421b896110c20a341b78b870f5e0c7c3018fcf12d90b164b9896309c614444b2886b2002095e199834708523d7c4b041f3891e37ac44590328293058401683050e02052472e41839706100a013cf1f001500964718a608003009c4768001057a233a000c18311f200042c488f5004e23b465988f080473f242b840218f0e0d4475a4001830623e401388ed00020b7c17482e511ae232c81688d28003060c47c868903ba2374012802110a2215c57981f102fe008c46b81f311a6290c16288cb0dee236c12b8901004e23b4000805f197623f2162c183094e23e20f9c02311ae0084012885715e607c40bf885115c60bbc0f788fd11c2237452d842880470084012885715e607cc135884f146e095c48088dd030623e401388ed0046353c0b982c511b6234c1b4834709460bac47283050961095e0c188f904ae233c17f88d705be009c47682c711ca2b7c47a85890d12060c47c82df004a008c4278a37058a0da43a742ff91ba060c47c802711da161427b8dce858f060c23442bd8b3a0ae61fa8a1e84af009c476859d1bb223c20f5c3130d29060e01388ed17560ae4320802711da039e2cc8d2710ca0ada013c0e703d6295407381eb004a) (ReplayFast.packedGroup 6 0xee3d88ae308fa1a9c35584b5096617342e5810307ae1144023803a801331242d380088b931af44df45bd820227a22a2c80310ce21d425a84b311f615122dcc24101dd16d60f980ee8b5b25ac0ef8968863b09ac6c283c6805f00bc18e459b805e2e5a000c02f0002172200ec001005e00722c2c001005e31c20c2c02f000206122b9c0011c0915b6000802f16a5159e0178001125d158e017892a809b00bc000804c8a9f00040178a3e8a8b00bc6a24537805e200228dc02f175114560178a448a2300bc2ea450f805e3dca281c0011bb913fe01780011e2d0d0e017834289b300046a444c3805e0004406436d805e00041b644b1800200bc605449b80023232234c001005e1eca03ec02f000201f2230c02f0002227a22cc02f1af910f6000802f104910c6000864a884b00bc33b4417800200bc2614403800200bc45943cf805e20ba1ddc00119bd0ec60008cc4869f00bc0008c1e865b00bc26c432580022baa163c001005e2f72134c0010e31001e000800684bf0004388425780021c52120c0010e1d08e6000802f14510836000802f0e8107ce01780010e790666000802f0e390656000802f0e6d019e000802f00cd0596017871a82a300bc39c4047805e011a0a4c02f0e6903f60178a4681df00bc5c840dd8002066206cc001005e1f0206bc96b12d2077c4b740a3868e3fca042ce811365020e2d784028103283c4d989f913de267c2958bd880bb0c0c1dd404380ba010c795802109ee1bd45858da70db5008602e804307ea3cac18282c5029200840778d6f01020ccc6c983470912020c5858eb7016a12ec2208175080607cc2ba868915ce213c4da8a371625020e6b783f50105020602e8043029235bc1fa8f2b060a0b140778081010713d47fe800b03e6138c0388bbf01462962040c3f51e560c141628161005a2c2c120807105562bbc0ca80fb045e28c41978573087a33a46dc843080870c1402e82c502920584077802d0d0e02041a380d90dea35bc02184bb10d609046bf85b303e63ce4344884f1576020c62c8283078a0da41c186cb0016180c42183a90b71020e6bf8468808701740a48305058a02041a380d90dea35bc0b080ef005a010c24480850782148434484e309ea2144427800b15760e0404183c513b2284467b82550659010e02e8149060a0b14040834701b21bd46b7831702c203bc016834f1afe07cc7b3868910a2215c4278ae317ce299455d8083202211cc06b80dd0d963cf40218abf031227a2021c0011afe22d44b789d313ee27b40d8804281bb35fc0a886c7173627b206bc347060a1b341b483b11f720ca2041c4e309f213d46c586cd0016083c520408180ba052401080ef005a032c06e8d930102020c344884f146e035c12080d90dea07cc7c9826918be2c4a06cc14902c200b4182825f082d035e2878515082d020e0168305010902060168305010a03bc010805d029202040b08a9101b203746c9802d060a1a2404180fd09c6404443583b081071a244288ae301b22b9c56e808319ee035c6a640dd80ba05240408161004203bc016830509122a4406c80dd0a42138c0428689109e03f455d8ae71cf233da07ec851109e1ec455d8e7912ea27644db89fd19ee12d4146831914710376077802100ba0524040816109122a4406c8687005a0c1406584bb088202145738333048216cc7b7826881b328244da89fb1422035e1b78abe810b15d41c98d7e80bb03bc02e808506660d1c03f80d9010a364c01680ef004201741a380d70f0e037203fc07f1f3d037602e802d01de00840428d93068e035c1f48175024d035e199847d01ae03f4344885115c60c9404189d70d42037207ec6d70946303a06ec33301b311f45738e1a81af11f406b83f51966402c56f8ce104ae180c31080c30942138c3648a0481af11f46bf868910a22b8c192808313ae27ec4f8828d0d422e22042c45900a6017401080ef005a0c14065807105560ab40cb8179010a03640ab80d701f60fb41fa83f1065e002c1348d7f071a1b8c34482390c5e2b3c42840d982ee05e402a805301ba03641c780c31fe603f40a640d98d0e059401385b301b2117c21283c481b30fc45ab80d919f9009e3798d59004d05961fa85731b4e128206ec17702f20594029868701ba03ec197820d07ea37243858a6e841b1a1c06582c704d20fb425080d919fa16cc1e785db1c8d037606580c31fe612841f683f504d10216038817702f20594065868701ba0214106814b1fe60f241e2870b0cd6198467085bb058d08360b280fb065e1182042c47d09fe243c280808514de1b4c45f820d1afe402c234ca031c222f3a06ec49b00e20594065868702ae037407d8cfd065e118427f890f010a0e342d988bf1b0d1186281846708de3a6c2e082c688b30c1403882ab032a3ad2212cce90dc50f3e1e4866f07890ec66cc8056858f23bc6bf8689109e28dc55d8851135e081c502426991de00bc0008d7f0d12214442b884f14ca2aec51b88f704720a343ce88fb06de081c0998459000a2f7211cc9ad135632b44b04207805e00043b4828d0f3a23ec1b78b1319aa04cc22c8bdd00ce02543c7820681af128406b82ac80bb0d74163805d06ba00b4182868716ce0aac06e80d7047201e41f88b5715122c44230846f080a15141e7423980ba0c145b380d706ba0aac0ab815d005a))) (q (q (ReplayFast.packedGroup 6 0xc0c51e413d85020f1c58d8ccf027a188210ec4c704390c4e4c8809302e2265466983130d1e2644049841e87a30fd46b3421d8d32200c433821c860f1a8c6b788ff0de2185c18343259372135c26a8ae31142306c01786a883eb074c4ea84a713710046008801503e90c560b083fe85eb0584179834706fe0f243848da0848b214403d807d12f9019e033879683bf0c3c41541d9891e2be40c4ce3f14f5026638485a305023e6466740938b6e02641ec8189158e0264351806d0f8a024c3838f2100be01b45d58d4a81272b14049418981320f6404c8f210311075e0eb81d92012099454641898d46026462081d3098a01b46b7818911c634a46a58c0d0eca3dac7c54189813234a404c87650d460264620806d1a9635bc3e28f8b048a16b40ef89e90312062c3838867153e32445d38f1083bf0b5c04c806d0f8a0a1435181d3098a35bc0ef860503662eec3838369199602a419a828f8666405a122c28513ee0c544aa89ed12de062c2958af1174d07ae0388211149616ec13281d882d7005c009849881cf3d1c68840078a56001a04cc0991236039a04cc0991ee2039a04cc0e70dde295c0f5816b048a039c04c884713d5026617a81d307a2133465a852b0d32171404c85db1a6d07ae0b5824503d60bd407381d30d320f44266899913d227dc14285c51a6e211c6064245982e039a0b5c1eb05ea039c0e983d112ee260c4488f2d1302001c60b8986800f1a6426688170b8a15dc04c886710d234dc676816b175e2f9c122828f07c20f8c003825f08961f8c11c84e9082a32e20f5c1eb15da039a0f5c0e705ea07ac01c859917560fd4375866683d7039c37781ea85eb2a84073c0e71c4e0c92073c32501ce0bd45a4809281cf12ac19280e708421bdc814442187a21a8c1bd842089572d2c192c3d11efe12ac03587c503a6139c3518d6f099a0dec0498f8b1a960a1434a80cb062a16b416b85bd03be18140d98bd111522f4c3648bbb0b9a172c1a0887906ea0ddc2cd8325147516f645685bc8d2b1a8c21046819ace15ac2b8817b0c0618a466c8de31fe512ae7bf837b0b320f443e283f501ce349465881d30c06238c5ae43d18b6e12ac1e8859900d61a8c48d8f0489570f442cc89db13ba14ac255806b0d463c142d889670aea27842e28a5312fe1a0466b899487a301ac4f089db0b8a294c35183d113ba3c1429585770d2a26543dd86ef12fe335c52b89668d2b12ac581868180d627842e28a5312fe1a5443386ad06721a0234ac97f17fe1e9c5a589668d030ed456343d180d6039a1dacfff0dde0bec7ec8d81166a11bc68942af869a0aba0b8c0091c8601ce03687c5037a01cc1b48f7d1cca2b1a039c3b51d2e01b4039885b0b621be434782d5046606f44fa8e0f0f8a25b44cd898503663dea004c00907b227944e38009094a3d844ac4009938e16dc4f886811422282434a89e501ce27ec80f83d10d3615dc004847d10ea25cc0498e5f17fe05c468d469b958a262c5a589a1050a1a0434a89e51ade16dc4f889fb203e14ac5e346959e421a045048d6f0b6e27c44b98093189a262c3b289a1050a34a44fd8f3d0d2314ac39441af8c1a06bc5dd447b963e11ea345c49b0a8111ee0f9847a88f311e402387ea8d0f09747eb4681908e280a33ec17703a919de08a80ec8b73029405585b88cdf2fcc5ba89b683930bdc0e48dc087f30b941fc448b8b5e122c20645e78c062cea1fcc58703161fd21cbc0c50b5e19fc13c8a2102b20fc4005435386a62742183c3971add0a0e35c8c2f07f108ae18386ef0455074e14180098012272c2f386410012272c62081d30f8a3dfc08d426d8c1a09b2335c1bd13a1179e1ec89d28ba7062c14282d7053e213458b85d10ae50c067048487091a1a2c00541d38012272c1ec81d2855f0bec59a837f0ba637120e9c0091396074c4eb85b7139a274c38387c503be2eac4e741d38012272c00689d080e71f1435a8d6f001a2dd201ec60b047100264dc87c50bce141401e800916e900f633585e70602264c2828f7f12ca00f416e894b0df60d74157403d8602264c3e285e70cd601cc563836f051a1a1c01e8f7f15f6074a335c7c50bce3dfc1da85050236002634386fb0011179e3e289d70b6e273403589d303be179a334cc1b0ae5179e07389ce8603179c4eb8ca10f8a16dc4e68d2306021a444e781df0b56274a2f3ce41194117565d886ca8b6f206c1bd438386ea20da141c84713a1074e146836f1f3900264ea89d11f4e1cfc7be83810706002c1bf899306d2170c039897d069a002457489cd1efe045c4b28d1115b2074c4e78629118d047650086e90d761ae42e181bd15362ba42f389ef023a17544c4866914260a0c1c288c30b6e1b72141c9c513c626cc1418d0908bd0a0e4ea86a107920f2c3358d0f05ee0a0a335c9f90a56267c66b84a512e20c3c4ab46698dd211ae6008885070a3cbc233846b10bd175637486bb15d2045c0908a9b13de06f435c85c3140e229c6688adb0baa1bf44fc45d58a5615dc2ea881914fe05fc15983051cc50d9609083650559198e5278ea28cc3052c6a046518c521702325c35d19b90e764208e0287370e6c1ce46438886151c701462f830e0cfc45b45f9821a0cb22face29140117c66bf8bce8bcb238c35345db850a39a22eac0850e91169e5bb89711e62267a1ebc1970e8d) (ReplayFast.packedGroup 6 0x1a942d680990b7a2744301811b039221444278abb0f0a1b2409a8243137216b44be85bd162e0a84052809d053e058404c88a118360c940c082410a62038c4e780ed1b7239fc03742438132180c3c288a1027e274c2e685cb01fa1efc2d689d102360c5c361897d050a264c1bc824304a6118c21984570c7907260e989d506d20eb455f8629139d046e2de89d303a627544be88a1134e046c04f824510e61a2450e879d0aea273c0e4899284b3074c4ea825902c20e6a12cc70104f204fc2d6825906aa046a12cc1d313aa0d4c12c839a86a71c04291427983a627542d6897d0b8606244eb870104f20d4c17282e712ca252c0b082590a4509e62e1818913ae09e40af866a86a7170c0c489d7027e074c4ea86891cde1e8c2f942798b8606244eb8701027e274c0e989d50132180c42b8be704f21494239864d109639ba13cc4dd0cd5062609f89d303a6275404c86030b5a25f428281890b1215f40f2c965057a273a0c4c6970b7a074c4ea8bcf0d12214442b884f15c62f9c55d854d0d520d04226413f8132062432d827f13ae04fc25d81e50efe19fa0f2c09909c607944ec862509f9079604c818904fe275c09f84bb04f216f4384860303a6275422981e5157909fe32d865d0e1217bc5288a4f09ba057c1e58525045b099c0a5846f001504fe13c85bd0132062432d865d0b861c240e989d5179e07942948fe30a4e012409f41e5831202640e989d502be056c2f686210d1d0626384809903a627542e78965031216044e7862102b62b440e989d50b9e25940c48581139e15d4815418983ea06244eb827903a627542d6897d0b9e2594172848f0132180c766860f09c62af44ec418983a62754247870903121d541cd418983a62754384809914f626e41af827f094e252c0b08ecd03120f2a0d4c281035106261339032813316b44be81d313aa08b41a989d30312275c0f283b9013225944e885d70782273c2c083a510a2027c80b89a689f3123c2d0867287830d4c4e983b90e12162c81c43b9939a07941a989d30312275c11685ad12fa00a44b283b910a2027c4d3901713a10ee62d6897d03a60c8c4ea43a58b7a074c34489d483cb0d4c4e9848f06660d4c4e9870903ca170c02483a5139a3e5c2f643a586a6274c1d2802912c90e961a989d30312275c13c85bd03a627542d6897d0b0e062c43d8f9a83cb0ccc1a989d30312275c13c85bd0e12074c4ea86730cf215d41dc8ae7097614a20c4c22d06a6274c0c4870903ca0f041d285170cda0f2a1e0c1e506a6274c384869483cb0d4c4e98709149e136c24685ef03ca19e20c4c7090312293c26d848d0bde14941dc867883131c240c483a514a219b43e843a5891a1c246a986630ce214720c4c70903121b043bf8a5086a727441a981bd13ad0d4e21089d913a208b42d688a1074a0d4a129c8a10b9603bc40380fd0d4635a428284bb078201942798252878308e422383c1001507d60fa894a889b1a8c6b481d313aa16f445086c90f0a13e407e844d0fd201946278a4889f313544dc444d826a03bc07e81f30f2610c42268d8f02cd0e961228251134d0d4e0e989d50b7a190450e867a815b1c045278c93078e057c056422d8b5a13e411642598e02137453d84db06be3cda116c3690b5a25f428281d313aa09644ec835313ae35bc11683a513a6121c81383ad1326269c609809f0f4a21cc8128cd500390e960e989d504b227641a989d71ade0da42d6897d0a0a228432083a4845b1a6c12c83531ade27641b481d313aa08b44e98abf0cae19ee33d89ce8d37074c4ea825913b20d4c4eb8d6f06d216b44be850511421c244e983a5957e273c1d2867b83a627543448d2d1cdd195e4eb83690b5a25f428288a1074b213c1228abb146e269c3c2837f0c1a264c1428133003908b60e989d504b227641a989d71ade08b41b485ad12fa1414704867b0b8615d43448851109e2b8c55d8a371fbe1e141bf8993050a04cc639801c86a7195c1d283528cd723cc4e843a58e02293c1d284db0a51195e1a983af8912293a1d6c3811f550d4e380835284b308b41b485ad12fa0e2c1c2838f071a13f460989a7001619ac4c986f50b5a25f44eb8a870f4a214415f81ab090609643f285270a3e057c22284e084b3074c4ea89d3110228743448965139e3224737422d84b20eb4116838f0906002a116c22d0e5a27640e989d5075a123c4e9822d06d235bc55f8d2d139d0e8e2e585b4845b0eb423983a3075e123c4e6826b03a627544e98e6f0d12215c5f386570b8617144e889d70d8216ec1168a7a875b0eb412c90328d2b06246e586c0875b0eb41d785268d1f27342bc89ce8cff17744e846679e8e37122edc6f506222e347938631001516b64dc81d313aa128c2d689ca82770bbc81383c502c604ec76445bd9372133c27c85ad83a62754253844b1295133e0e989d5099e272a2bbc52b009e159a27cc4f912f90a6e29f829b0d5113e60e989d505ce252c16d899305ca22ac4b244ab85023e82225cd970085104621089d887a719dc194439b889626e2183c3070dce0f4a183c7df14da0e6a13cc30711b10566299825681c31a8c0e989d50d1215d401b82bd139e15f42bc89d3139a123c33f829307e203840058279082208da070c4f90186056429080e102421382225c4a71295108655a89d0883f2644253894487ff)) (q (ReplayFast.packedGroup 6 0x16bc2d48d4a842b15f42b0420b8d3e1b32004c0090be9082600485a682db00240b6411d801204720fbc00908d507ae0048646810b00240424081801202020f1c0091c5d07560048c528387002417541a580123f720d0c0091e5d05e60048e1c82e300247274145801238ca0a1c00912e1050600489e2827f002445c41378012267a08bc009140d0456004870a8227002450640f580122712076c0091311038e004895681c300244fc4093801227ba044c0090b6501ce0048a1280df031c556404b922e01c2012c0250126009403c839501c6082c0384025804a243c7ec4025872a009402580e1011201bc1db832a80df0e54012804b01c201bc0398179028203b470980530226360c71e829f00da188c708801b181a25b44f58a6b130901ce1ca80e116fd012e118807307a500967638009072a0b3416a82d3035601b404c80f503aa05ec02583311c0e05140d28da50c0628046068fc71afe214442b8ae314ca15844fd802513b903d61ca8c3080db0e5403682d301ea29f403840f980da3b1a07ac39500da0b4c07a817b04ba0c9c11840f581ea0e54198804b1b6e381a07ac3950662045403682d30bda03d4487865f064103d6036809385fa01c203fc1c300e101b6036807080e708c410a805101d901b61ca806f041601b2037cdf1009501b603684fd1e5101b6062806b8012398a025c329027e0cc200cd00b1ade012c03f8d8907320064195806b1bf61b7c1de814c803335bc0258d89028201c40048d6f009618b403f80990d32189c6c48399003227c41848cc1086a30f419989fb141a185c60e857d0aa205fc0bb819705a63eda00cc06f0012026434c8d6f0096189c4fd8a0d00fe36241cc809300da00640a0807280db002404c86991ade012c31389fb141a185c60e857d0a6a180c1f6806c812735bc03f804b1b120e6480b407380e6268416d8347131501be0358d6f009636240378145094101be03f8d6f009636241cc824280d701fc6b7804b1b1237c4108806e8033026434c8d6f009601fc6c4839905aa01ac00c89a080d700240358a0c80e700243018a0d059a0b4c16a8ef480db2ae47de406b85b62b6c4c5404b80e201fc6b783851519006e0048a00801b078c11640098036002455083128013006c3b9801b17fa006c2db8f4b0b56211c7078599181a1bbc58c85b10aea0034563828d00da01ac16a89f500120a0c19989c1130a18740254009801a002404988c8803716dc0068ac7003603e45fd83d90ea1006e07a801b001a2b1c08b8b5f046601cc3a840f585f6390c43280f5022f00240498f6680d7003456386a10131012e4a78691128100ee0fb8a6e801b00343828b0d001b012c006803b0d460d3437d8171050500ee7bf804b007601ac18983170012024c4e18f67137e258c4de822b080625ea025c00d026e0a8201dc06b00372eac2cc870510920ada006c01b06f6003200dc01b02e2024c06d400d80361c1c00d81710126325c00d81710126003403687c507b23bea00dc09900d60c4c18b81170012024c34c889d1376036c4b1828f003626f40a1897b1d4a0a1416b84031386242c3e285d306820cfc2b98b1515c618ec68d8eef008e0f9200dc28f022e002404980db0036211c3e2803b0c0618142dd89171386082402581a1187d00ee08b80090126036c035828f1d5e227404c86991ff21b2443a8873175e07ac2ba859f0aca00ec4e141eb822e002404980db051e155400d806b03d60c32147c1170012024c06d847d00d626fc16387c51ff20ac42c68681064a180c3148bd3075a0a3a192c58d17d632143438d630b810ac608b8009012626fc16387c51ff226ec04c8699137a0ac403889171eda170c6d48872858f189c7ff42b18c0618545ae85c51385050e08b80090126036c1a3870d1cb608bc19783290226050a08bc0710e7e23444798d11022e3e9a157c46f08c61482070c17b01c229f213cc34b01f501ae1da827905f6002404988650ee201ac7b342a18012024c4e0429f921e369213cc6fb055d096e56389b284b31f145074207859e1244664400596020a341038005058d094e1458256848b0e146ed42439cfe01c20f1cbcd121d05be0b781e2845b1ba45e68b2d1f8507d62b085650a620fba0f2c6e91065074e3748aa6839311dc22441a386ea1bb20c4c34705620ab418181a28133026426740278de6009c64c890e804f1bcc5ea8026830301c41088f1280f701ec5f1413f822a03ea08dc1990c25038e1c880e18cee0cc204cc1d313aa0264301813f13a6038c271842113b208b408d870113ae35a42de86c9157a21d42c48b0712ca26e425380e11295046e0c0813f03a6275421089d901c6138c04c86032066099412d811b079a0f2c16a8abd0cde0d346b74181827e074c4ea842113b20264071846f09c6180c2d6897d02c2056c289894b19b20b9c08d8abd0cde2e4c6b7411b93a6074c4ea85890afa259454a89ce81c710442d68099027e274c12c8d6913ae16f44e8860302360724071818110a22b8c14786aa81c709e412c89d71ad206240fa85ad013204fc4e985bd13a2180c08d81c9137206040f28bd700a6038a0f2c1d313aa04fc4e9825913ae062435281f50b7a16b44be830f05f225944c98589050a12540f041818b7a04fc4e981d313aa220450e81e481c704fc4e985cb0b9a22844dc84d701de) (q (ReplayFast.packedGroup 6 0x17ec21f81f881bf00ac16d825d037a338a03bc0df0412357403b82d500122ac40ae85a901d300dc06180e9001602cc08f8fe681bf0e1c01580ed05b2038c06f815d07ed037e11d80df029a0454089801901da01dc2e182d5034221cc571809f0d52096c19983d8834308ec06f814d022a05040898019022e090c01580ed050a01dc16a8c6f04060f240d0836f044a096a0d0c1a10281080e2e18369075a1b343658b0104b6006c273860d032a08e419c893f1baa2e1455887630f16219c68580ff192232f415241a188221b320a6c23b0226037c00c8117048600ac07682d901c601dc2e1820905aa05840d0800b04ee080c439823f078a0da40a6423f85aa170c076823b0032037c089802b05b2038c0b080770342002c1048277040621cc08b8243044a096c1b7814c844b0d2c1fb420395c6027c354825b06660e041e2414d8d96180c302814c834300ac07682d901c605840618208829b089407040c381862c1206fc0df0bd20d8206fc0770342082416a80df050217ac3798fcc81bf01dc0d0802b01da0b64071820905aa080c75480df121e09dc2d48cf50a8e0e3206fc31f05aa082403b802b01da0b6407181a104063aa411f827d04ee0f0c00580c3029a037c221838c81bf18dc06f423f841201dc01580ed05b2038c0d08403047e002c63e8008847f055c5fb80c3047e3b640a644038bc200221c6c0370b52103218fc2d5041201dc01580ed05b2038c0d086df0342243c2808277078e3f346f6869319b200dc5fc420382c21bd41e682eb04ee002c27e8e6c80ef170c0158209070e0e3404c839105b60a1416c80e306c20064089807709f6058437a826b04ba131420186e106d20e1412d83390d5a21843d7831f0406356c23f845d0b8217f2201c4fb0c5a118c7c0852484d709f411f8ee680ef00ac1c882db0226006408b814100560e4416d82d901c60a1404c807900ee08242d4825d04d618c45b2426b897a00dc530886917ce01e407080cd1a6e09ac6b2847307e2102a1b0c5f306c204721c6c38700560b54121838d080603b416c80e304ba08ec28285c30032044c08a8bc310c22aec00d8ab102ba104436688fb06d2096c1a583c88823139c04c440380760e3616a820900560e3416d897f1aba05840048ab107f700dc2d4848302722c4461d438d871a0fde5588008871b05041c381170b860e3413582090282212c0898019005603b416c80e302c2090c22384f507ee038430283fb06ea0ddc10687c9095d0fee3658f9110ee12ec5f3852108e6194a1fbc59107ee287a1c6c02b01da0b640718209071a1c040efc36103bd0e360298051070e08242fe85a9005603b416c80e3041201e4066862904490e1e2eb8008844b157c644406789da13ac36286c70caa0894627806702cd099615e82088477177c0044147846e16bc1408265042e0332015c1371aba00ac4ca8991094604da01dc4a304b900ae1048037026e0b540b0839b047603a401d8489015a00ac4d186f5070e0f2413e811f1b0a0d9a015c1370476120c1cd803b041200dc5b5816105aa00ac15e80c31332002c13b81468057082409b823b090600dc5b5802b1b6908ee6ae839b0076082401b8b6b05aa0e34121823b07f600ae0e0802a87f740cc01b816101d2404409080b2847708ec15e8998871b35741c684fd1ab508ee01b8161028e09f40fc8e750b52064e0fe819300e107e63808a7b0a51051e0ff83cd0b521c0473a403b85aa082401b816101d22dac0a382bd13320fec0fc8a910816101420182430b5213d48198e75164a09dc3808de9007507e610482d50912120c005845f04ee090c592803b83fe07e42d4823b1cea1c0401d4403806e404420584050b5212121fdc209006e0b540b08b6b028e0af44cc83f1093e00ac0058b2508be09dc6e8824303fe064c1fd8bef1ce90e6e6ae820907363b342658661046d10062bf857d02850ff614a82e500c50f964ff807b135d0b360e8843b05990a46148850283531c240d443d9875a0f221e9c48f0fb90f066c9848d1bd50ee616c80e286a31e1c1a88de085e70bcc64d8324876f152c2a4885d0d6e11043598a9d09bd008e2c78d2d07ea008a1dac3e91fc90e9e0a083a5894a038a09ec6ff06ba07bc7ad813d0d82048426f8055146201a405843a185c6038a154c58f07ea0aa403841b58fae1f6c12f81b503310e6603881811c6a30f21c8c39107310e6e6ae8f4f04110e3610486f5071a09dc1c3439992fe2bfc0764395837a26121c8cab513090e1e16a8cc71ab9073e0e78c8084eb193c215865484c701a41318b6882cf059c13a437b85de403a09ec59702790d7e351801918ed0d5635180190d550d4e3518019144d0046008850e8233199408c413d860604f20d7c375035d01d603a8b5a830b2a040c243318d3232e2197c3a709010cae11f8f40864f004c2dc4169885e05a2192c2f30aa5013600a804c86431c0461043138b52100210bc59d042d005e00b854e861b386c0894309870e231217ec6f307f90bee37a8310805f005401742eb8092286a16bc70107410b4e3798e7a833716a40cd42299bfe044a001c22900050b1e2f18fda856f3bfc08b42b1981e03d2150cfd102810a7e711825a851f3ec408942839caa024a12ecec101e9090e715825884671b5c0a04231942a03d2116ca1701d9018e03181428457) (ReplayFast.packedGroup 6 0x177c141c5a9183201c2109c35d0bbe34d41098365086e137a138cf0f1299098e1a6837f202d098681382cc8023098400880b303de00b40348ea1046b098c33e8068844b08940e8d02708ad04ee1778225204e04ec0e88234844b08bc78982251f5901be0378ff084c302cc00880a104c222ac3a842618142004405981c18dee0a7a056c94905ce25ea008c0a1023e02cc01080ad132e00444d5836f0d3e02840048751157e0a0a056c0b30042028405980cb0022002469f8a1910a2213c55d8a37038234cc0508011015a1d4414f40ad814200440048a190166032c69f8851109e2aec51b81c104c20774056869f053d02b650c8851109e28dc55d876919ce0e0c0998239041a1d843bd80ad053d09864278abb15aa128c73541c1932a29344d4813306de00143ce40118022028408fcf0713c1004600880458142394a008c0110142385a008c0b30382047c059804500220284739404595de1d1c479822f19d63c4c1d64011814202cc08f80450132160c18b80cb0d3a28d42518963002225ea022ca19109e2aec4288b170b060c5c06586a3132a22945268967004225fc142818b0022182c58f8a690b8e14da008ca19109e2aec1c18a3710ae2bcc2c186a3050a40940c583f903e622dc08487b7068a088c0228010823f02cc08f81c18042002208fc0a1013228644278abb023e265415e8df2823f047c0b7c4a301b5047e059802101422864526897f050a214415e8b8913b902ce050806a816312f442940ad8d3e327c4938b13051a0dbc0b740a1837a281442581bd01421c0405680b102c20be40628b59204e3fbc1ea82d0816302840568701023e366c26e80b101660dfc13040b181623d6a08fc0a1015a1c0408f87011eb60bbc72e815f0161047e5c980b39c9226bc253805f128502b608f82f70e021b3c31a80b30a3e136c056902707e20704238411f861240ca059c2f70906122405940639d7a018a059d027015902860de811f00e6303471b80a101660024344885714ca3b12059c0a10e0202cc72c40a1823e3034039832b00121a244288e5901420d341388d3f18350cae38083030c9629ec1958a8a823f06f415e816d023e27fc0048689109e28dc55d8851162e026434e8a35138222c44f58985133625b42838285204a06bc0c58c1b041a0f7c1b0411f8e02070c059c30502c23972050c11f0165026e14680f3016e028404d4387933a261c4fb828517110d862968256839f073c7d641598c76056460d41fd89ca07f218fc1ab1fa50c561cb895085b7357c4c042d992c222ac4a342b98d3a13bc22884b284970a94125862b2065092e152824b16150a961fa8ba100e10a762ba8073057205b213bc27504ed0a6e11c81f301fa158c1f18c0285070af44f4408f811e002a13bc4790ca909c634f887c84a70a24129426b857a050a12ec3ed0bcd090e20c85c0844b11943284217818a038a0ffc69d09ce2af20fec4e9047107ee09b825b010a350a0e0c437083504462438a2f14f20844088834b08ce2a7429241578b1e0f4209cce19022503a62d781fa819b131469b407786ea18440dc85d4801308240048281044a085c2d78053846e03340e080708077027c6a8402b8b5e066c02b815d01d10026015803b027e01dc112820905aa045c01b80090226014c12c809904ba04e40a082bd01c2001c04985a90186006c6c485bb00963c2c0fe81ff04ee22ba061c157018504e60b08139062a048412141a1898a0262029c03b00121b0c10481a100a600ec112820905aa0594208814084770f241a5824282cb16a40cd803702c20a4c11d805680a700ec0048113022e1b0c00c802b01da0a1409f822504120af40bc80e10a6a181412e86c910ea21cc571854d14ce04ac0b281490ff631740298141099a075414e823e84cb01941f7423f8fe21d2c7928498845718ec1f3405381961414257400980ee002452786bf00120824112807704560b5426f815d024204e2004c23f00120894104807705aa014c12183bd0d7d090e01b8c34847f002437482430076082411280770456050408b802b01da0a1404c84410d3a139c13280e104063144049400984120af411f80990882014c004826b03ca00ec104822500ee08ac0a0824309ce3144040426b869a2ba211fcac9001108ae38080b31b360ebc3aa41478826095a097c3830d9210c436540618f262024138806100ca13ca01ec60d0079037e06f850d16522044407860d0c162b8c55d854d180a31bc1d140df86be134c59f40b38e023b9c360827d14f500760978239003a03cc1dd874a80b3051c02c403b80560b6c01d898b04ba128c1ca897e8077089401582db007625fc0b0820907221a8c06f82d502720af40598d4b045608ee1fd80e881bf097401582db0736338a03bc22504120b5403b80df050208020efc28114a21bfc0ef4201806e16bc418823d040108960158d5d077203b20fcc1e50035037e00481f903ca037c104807703f2089401582830b8603b41428019022602640a084bf057a03842958d36844b2ad408f41f98412037c03b81f9023e06f40d0411f82c2047c2fb41f9841200ac03b828301be090c08b80ed013207e40a0828509ce080c15e80e0840714ac3028c2483f31a7404c41a1857a05e20a6cb1515c60a6a06fc0770056082416d839101be0af46a540df81be002208fc70104d6))))) (q (q (q (ReplayFast.packedGroup 6 0x208439281a10931067e07680f501c214ac00f800d050a04dc07a8113034212643f98a5f033e150200fc011001a044c24a8299052e2fa400f419f8036170c0bf818b033e050a0e9c281061e08020e7c00d01ea044c00885cf0b86033404c414d80220d0426b80ab066904b600886111dd90236046897b023217240a689bd137e04b40e6c027139104b600885790d12213c55d885714ca013c4288099001a00444e3889d13822b8c3e687b10b26159c27886cd0e1206f40968c8a829b25ec0e680ac821700441a08ae70216078204bc00d07223e94143802513550236013808d0232025c247814d0aea35fc25381d3129d053600689f1094e253c0e6868910a22b8c04f89ab0e123b340b08099206610a41998ea6811b04640a6808d0af2161c0ec408d8232025c0a681cf039a02340ddc9fd0a5600443448851162a2b8c28387cd14ce306c142828b1346005c4558a930a81023600881cd02321a244288857109e2c54571850714ca2aec51b8b550f9a299c08f81d90a563b54046804f02a2159c3be90250376306c3ea83ed0996400c37b895e83b3123c4b585af03a700dc20684851ccd073e00689fb002214ac2bc81cd0d12214460d800d050e0a144da86f7134107361fe81cb9d9a132c11b86611e9d053604b8119029a00240e681c71dee00440e5868910a2215c4278b1515c6299455d8a3716aa1f345339025094e15dc4a8414d9dee071c0a681cd8af23c020a6c011056a123c0e582d500c60b9c38485cf050200a418a85c30c0614ac0a688730f0a1b241b484e3078e0bac75b41cb80221a244288857109e2c54571850714ca2aec5aa87cd14ce047c2538951128214ac76a808d11121df40dd8b990051071e0068ed6837b123c5f085290a3240ca0cfc70905020bdc0da80e90c36071c10f8e08812f00344c6811905b6262c0cf800912ee1a245838ed10132131400680111122262c04b854482ab1c242e782810052170c2ee86030c36055422d419f807e3b4209dc09f135d047e008858703160c8c4288b1515c62c5c28387cd14ce1cec1ef80ef002e1a2a08cc119023b3cac2ca862103990466659801b027a32cc72b40f39da225ea022c34b027500660068a0280230064006c00d10960042006c0110e020114554801b002201141b1800c808b00440de811f002206f400d8099008a009c5024059875a002c0ad83c8808b00441ab8011008a39640b082b50d3a34fc4d7836f1d9a076402c84e30c063034368405982c21c04733848f0b2a076453d827f1a0d01160088e5902c2266c17c83211ccd00fe17c82c48023004401f819f06ba0bfc160403f823203d40a080590286011409b813f00220d74049819f007e045c0b6811d04b2072c12d80990d3e12f42738bd911f621cc43b87b117ce130425a80f301e20eec24d803d0ac6193c13783b0839700440cf806b05be2bbc47984df1bbe01c20cfc01b023300340138045002202ce010806a802302cc0fc80b3023200fc0084119803602ce00680b30396394a059c00d01660464251813d9966270208cc0b3001a009c3208045001201643518d7f094639cc44e897b137a258c2e489bf050a1d447e38a6b1d4a06cc23083f910ae22dc2178af3120e042428840b3801a009c37f805912fe277c2ec8b61033d011602280b3080e011405981ef00b2070417781ef00b204f408c81ce83971bfc02c8a9b08463fac52740b381661bdc03540b3808a0c1c05980591c49067e2ad8e8916fa0a7a064c52f0a7d02ce0648045801a006c059804503de067c0cb82ef04c6084a059c045001a016405986e903a604745278a7108821fe400d4045801a011400d8be50dd20e2c36e846f0282343c0e580a0808b003400d80b300b207bc1ae8045038308d403540c9807e006a02cc0c90dfe07040ef88ab00b1070603582d7019106d60ad8389079904ee1d683ca8193032409d802d00d50326064813b837a047e006801a819300340fc80b3801a006c008c00d002202cc1318144816702cc2ef800d0022050c12c814101da045c09f8009026e0a1407a8145013237d434e84e7097a0edc2ba834501c218140d986c90e522eec43a88730a620ddc5db8baf0f6205cc2b284b50c120ae404a81b48167004400681410166032407a406f80e201bc15240c9801a051437b83a48167003407680110286024c0c58259022e1a8c00481370ea20a1407a80b301c206cc2308b371dc6209a059c00d04b200440a280f5069a002407681430126062c0a080990d3a139c25e80b30c520eb480b40b387ea05b47e981ab0d0e17042078d17075212cc202880300621e0c0f84011801a050400888ab001a02861d280f4802300340768137057a0b34006811704b2038414281410126026434e84e704050036008800d001e0282006c0110dd2003405081bd0e9e13dc188838f0ffa12846818fe302c20322050c01103ca394a006c00d0021011617782250275004600880a10ab50046008804501660bfc0f740b381660084022c0990142047c02280a105a21d4405981c105a20044004832b068a128c1188d1f03fd0d162ef858f103e3f947ac862907d2217420c85be8657002400885df01420b443a8869d132a25fc4b3823313520a140d78881146a37d442b884f076e299455d8a37026608343ec858f13ba35d465481f485a302847298011059b) (ReplayFast.packedGroup 6 0x2a9400d4053803e0a74006801100be21cc41d87a5000209640498113003e045c2e280f501da04fc029886717fe1fc404b809d026e0a14099803d8706053401e80fd030a13541f180a509310276000809301ea007c08b805f00a621843d7886704b202640068011014e044c07685c5012e32445ff88450139029e00681130b8a03b41a080ab0d5e06943e58142813b003400888731076141408985c501da005c0a187cb04b6069419c8887013a02a405280e3030a368c3b6803d016a029c0f1837301e21d0a00bc18b18960f7c00b4053801a096408985c500a5025e19f818d10f500f60088239007a2c7c46f405f801a000412c80930226007c08b85c501ea2b8c029cd6101310006006801f0002017c02989bb12f626f44e389c30b92171404c8a6b097e258c1a9806b11560022029c00100a63852046c01102b1014e00f800119c6014c046800907fa128c4558270811b02b404c405f80be25ec04b800d00be271c4de801f13860004285405f800238540008ce300be0232056c4c506a632fa046c0530002338c25182bd0119014e006830d0003003400f800112f626f44e389c30b8a014c2e48f6714d6258c06d89a5013e214450c800f0011014e00089bd12f6007c4e182b100a6025e00480ad012322ac1fe4053801a00444e3897b0b8a227428283531432214442b884f162a2b8c3d8809f15e62aec3e686a9134a27041a080db154a258c75289c90e7629ac123832d01fa03bc341852d093628d411c8b8b07f2105404884f1097100060068011003e000404c86f500a627c42ed8073021e00246978097181a3844066410f801a00444f88099098a2f3c55a88e280a7003400086f50722007c029810f05aa00241fe82e71a5e00941c5895302c23fbc6f383c904fa13f45a68367024618e2087c01f00a601cc00086f500c2004404c84c506a6129c4aa868910a2374c1c34061956a0062029c5db00030034008801f000201cc0298505023e1a24087885110ae213c45489f113da27cc4f48ae317ce299455d809f14ce15340958f3b157e03f436481350f7e04a41bc842508623e0c2b28655095a06cc0304129802201946278276823f003400f800100a600241fe82e711563c42087c00d00e61a244288b1516aa043c04f84a71f263c4437b8f8b03760044142868910a22b8c53387cd109e28dc55d885714ca2f9c08f902519aa04a44fb85c5025603f428a803d0c9d04a60088576821f003400880730d12214458a8b55109e2aec42b8a65162e3cf45048a1113f62e943658fbd0d9214ac615812d026a115414d82bb198615b2053c011025100060068053003e017c00089f113da27cc05389971f4a05340878689027b0af40b6410f801a00444f888a910a2213c5718abb146e15340958bad204a03f47c1803d0d9213bc04c40a7894e253c5cf80c505f20a942b482ce80bf002436783fc8003014c00f84a70132029c00084c506a622d415e811f12dd0006008800d117a0a3c5048a1113421a2414282bd10a2215c427874912e6397c02f8b15162e2bcc4368b7b07f20f7c0558000814f003412586cf1c2205b44ff868910a22c54755849306a6280a029c98d001a007c4c580530012129c4a186f711562d0c4bc4053801a26044c5801f130e06841a9401f804e029c00f825900a6002408780ec80a7009c00680a701da007c07a806b0062044c0a080930c82096407580e1021e04dc09e81430b5e0a04029413d802214ac42a818b0cd1043e03580ff81a61bdc020825a81d732cc00d40e9929a1bdc4d440a7803e029c00480eb01d225ea075c01f014e002467180e987fa034e455806a814f007c053897b137a0734006801100d6271c4dd889d027a26fc2bc868910a2215c4278ae3013e299455d8a370f9a0d7c14f8a850ace409437b8990814f007c70a801f19c6029c25189dd004e0034008852b0af2128c45289e500d6156c344811f10a2215c427896715c6299455d8a3711561f34533804f1ce6408c2b340a7801a007c67184a3057a2794046c8a5023e259a00fc01f011a03b406980a70285034e384801f00120b542d785cf00520a0403f81b5034e08f430d89130bfe0b2c81340a785aa0b8c047c2c501c5007e013801e80630a1c142825b0dee04da00fc01f0062023408c80e1012615ec0a1852b039d01fe14082f700fe03a2018c011003e123c04681190126038429580f501da00c41ee849718361d2441387990546062c0a1802904ba020a018c01f0232023404980e101da00c4047814303a6173a047c0110a56062c3a28d1a8063007c04681190126038407a80ed01c602a41268143002214ac2e785c310c5007e046811901c2024c00f857b028615d40768285026e0a1c12d870906fe173c014828105ee2dfc17581b50596336200fc0ed05160a2407a813f0a0a007c1f082410fee00c406584ae806300340708259006203d424b811301c6023c145828914fe208c56582a7014e0cfc00b408f850a04dc1ee828b031610f40a180ff0b5e173c01483091086177431f4031801a0a24145813f01ea0f84120872b04a61e54249849707ba0a1409b828704b6123c08986410b86006c2e8853b002e0d04153879f19222bcc53285cf028606c419b8273006200cc0f6840501a606ac0878dc707e203ac047401f801a03b4070852b01ea044c00f819f0a7a)) (q (ReplayFast.packedGroup 6 0x7ac0048091010607c4087828b023d0246004802b130625dc4c3897906de0a2a041c02b03d6020c65489a900762652041c02b03d6128c739829f1a3e00ea03fcebd074203b2015c07f00560bf4004407f812201fc076802b00120b5416280e305c6050c0008095003501fe01582d50122002416280630002123c2e781c500fe151c041409181220504050809101da00ac07f80088083032c0a08113056a1bdc12d804116e2027c0ee837106e621cc176827703e61eb207fc0ff04b10246048806a838b0fc48138ef28123327401580910011047625f89ba8057009c015403f85b625ea015c001007e162c015811d091e0fd415e8dae835305fc13740bd817a067a0adc4a70b02250201fc02b000200fc00fc13b0b421c24074815b003e00e416281771b0a0ecc7a2401f81d21684247870908160a4c1f881a5001609ec00f41778e123b340b08ea72065056e074870903520a0401481a502be3f8c00f403f807e00ac09dc15b0e12123c54b403f807e000401585a1002e006a01fc00102ee12ec01f80e5131a26dc102817f038a281201fc02b000200fc2d08017003100fe0158177097600fc00085a1002e261201fc13b06720814123817f007d07162d08b4e807f027c43981c51e1a3b3401f84e31ced07162c0822b038a107c03f849c838b00fc162830f12bd04ee00089a5135a168400b813b0d12129c2c08947039625820bbc02b000203a6247870915f2147c0af90330bda09ec1e940958e12168c14081b5002f175c00b402b812a0004015801b0bae008a04ac02b000203a415e809513bd03a6168802b000202ee04c855b1a5a008c3018d6a812b191442e8cb680570004015875101d203b412c825b01ea050409f8113094a01ac01886f7012a05dc4394095826e044c0a180e1027e069c13b81b3029a133432081770f021e9452e817306ea07cc0ca872b0f221d6401980bb07b632ac04a8241067e026407784e7043a067c2ab81ba82ef14d43208ae30f62026427381c481d3156c01587510c8205dc0ed89dd12fe259c2c0868910ae213c5798a65157628dc4ee89670b0203e425380e9132a35d411bc1a304fe18bc03cc24d00f1076e0158751094605de320897b137e26944b185810d12215c4278af3157628dc4dd827712c61604091806b09521bdc4c88eaf034609fc317807983e6136449d402b80020a042d1806b061e08dc67a803701a605dc0ed807900560fa424542db8246027c4d242d786fe3bca168c4a3024504ee09d8850859f170c7ca42cd80f2186418042cb86fe0ca2105c4f1041508ae04f87a5007615644934011802208aa11fc011047d04be008812e80ef004403b42c180220e0a148c011052107ee00881fa803b004400e40df8022037a0a3c011028d0036006886a8273003409c42bb8022164a15cc00d1f2508a60068228804b0034012400580220012158c01108f506be00881ae854f004439442a3801a180214ec0110be10a6e00885e485330044303429780222f3a147c0110c11059e00881668517004455f42898022335213fc011204909f60068bec84ef00445424273801a2d0a138c00d1e7909be0088b4684d700347884263802218ea12ec0110d09094e00886d083ab00340ea424d80221ffa123c01115cd04ae008812a8483004419a4231802239e2113c011177508960068f8a843f00347ba4217801a3d9a109c0111889080e0088a66840300341864179801a05e20fcc011157907c60068e6083df004440241ed8022387a0f2c00d1c59078e0088b2883c3004423441df8022339a0ecc01119d9074e008854c839f004459341cd80222c020ddc0110e9506c60088c1a834f004463741a5801a13820d0c00d1179067e00886c8831b0044365418b802212d20c2c011096d056600886cc822b003408a413d801a2682089c00d022504ce006898a825b00344ac4123801a271a08fc00d1411043e00689fa81f300344f240e5801a2842066c00d13e1032600886a6816b004435440ad801a25ca055c00d1369029e3ec81f4812f00442e886a9044e14fa027c0110af21a244278abb10ae2994428804f067a228a027c01115c60cec2bc852b009e3b542b3834f1015005e384861b0ce619d42438016810f04c41be405f8022021a022c0110b96131c5e7403d8e123b7c819401f82be011200bc27b00150006006801f0002024c0768117002e05e4039803d0012003400882d5022603d404c84c5012603842e286a710ce2ffc3d3814300a70e2c0df403d822e0034008811301ea026426280e10a5617140768ced0d4e219c5ff8afd0f4e13fc0a181a501f200340088113026e0a1406640178002005c16a800900de006a00bc00100a603d4049801f022e03b401e813d002200340898137050a05342e28141099a1a9c4338097002e09aa01ec011001a0004029814101ea024c089801f022e171426686a710ce03b401e80a701ca050c0b68097002d00f600f813d001a004400082590126044c00f81170b8a014c07a8141099a1a9c4308abb10d22f9c43387f117fe03b409f809700be04dc1428c6f0079017e008800d0002044c04980ed003e045c2e2805301ea050426686a710ce025c05380170d9e050a00bcc9117fe062c064801680a7014c000805f0002007c00486cf0012027616a80ed0286051417182171669014e000805300bf) (q (ReplayFast.packedGroup 6 0x13144dd407b80f6003c000858f00e234b41fa8b810c62243c8034095801e020e03c800080f7017c3a8807b00120ff4770806280f7003c000805f005607ac03d8689017608ca03dc00f0002213c55d885115c634b430180990046067c2e184e71ac226ea03cc58f173d017e15e800e802328d402285b4801f003c0088015825a129c09140118022017c05c805f0056003c08f8133002a0ff405f884f146e215c53280ad021e15f413880e503f2138c37b813d0366318c0b9405f8056003c00a801100c2079200ac001010e0042007c00f00220054004898307fa0b9c0a78950801f003c00880150012017c031806d818a2d64032d02718c9017e45580f2801f005400783fd002a0b5c004400f802a0024008805f07fa053c173800f12b5017e00a82e705ca0ff4041800905aa181416c809f10e61e14023c369037d005604180110a0a00ac023805f11220e441168983131a1a24672828b10a2215c42781f915c61ec45f38a65157604d404c8045146a00544bb81a304721ef4032806d01fa2b5c2648531048e1054081818480db1a244278abb034607cc3f3879110ae01145f3816701a101962e6864f044602d200ac6f701e5004e00980151612225202fc0470106004403680990172017c4cc89fd00ca36cc008805f01820002032c2850d12011451a810b10a2213c5718abb146e074c5d6827f1795017e0088047017202640368317010614142be8a1d008a214442b884f15c6299451b81d30576017c03c897511ce23044d181b301fa0a1415f87bf0fae04c41be80d900ca07d203cca1d10a22b8c15d81d3109e2aec58b857d008a181451a819f09e201e414281a3154616d203cca1d109e2aec42b8be7112a03da02fca1d10a22b8c15d81d3109e28dc42b8a65162e15f402280b9000214d40ee805f1182268c142826300f2021c4ad4079850a03f42be807900f5017e0ee8a1d10a22b8c15d81d3109e2aec42b8be70afa011418b85050c0a0a2c51a819f09e2025444a805e812b28744288ae303a6213c55d885717ce2c5c1428aa3012901b602386f71e1a011c37b8011000201b415a8317010614142be8a1d10a22b8c0e980990576011477c8a1d109e2aec42b8a6517ce214458b857d0c0a0a2c25681f909e215b412782150d062a8c07bc0ef0f6a03da07fc1d30256080c07e4047808e020c1c8898d005608b4344889112f2024603e8098808f020c0088047017e214442b884f15c62c5c04f8be7157628dc0e98899135a25842be80990576011407e80911a7e263c4d781b314722ad40b989b7026212b40d78238812315f402280fd0f7e141401582b5012203de2be8605051607e4278812906f102fe4408a1d12d5011e00080830022077404c8047017e03060438f0c817f34fc015857d143a0114085885110ae213c5718b17013e2f9c55d81d31132263c04a89b7156a0f9204ac57d0c0a2eb405040478002020c008804701823c32023c02b143a214404f8047012326dc81083e480db4084036408380560adc01589870122020c0088095141602e637a838518f10256065802b13ee261c04883fd1766213c51b8abb10ae2994579808312de160437b899d036608da048c011000200ac15b8087861e059203dc15102921ddc0c787c704ad01e60db8a63058602e42c2406787163bca02fc1290ad90046008806a808f0a2c019c3691de5004601f8011019600ac03d820900be1b0c04c8391006622944ee89e1054226544b38d75176601143178285147203dc4288857109e042c1318a65146e054402380788067032c008807b00be0e4404c8209097e019c019896b0b1203dc14b8247135a170c199839913e900ce015801100f608245d9884f146e215c5798851162e032c02f8391013212fc0338401048e0ce41a082970b9a011436184a31ce60a14551815102921f0c397803312c606cc51c80bf010e0b0a03cc7c30fb60b0c09880d906fa09942b2406780563c1a02fc20900561d440f5805f12fe229465489dd13c20a844ca89671aea07e45d9828b050a18bc09a8857109e0dd40858a651576159412683cf008a130a02fc2090056019c672822d1306261c0fc8dfd0516215c02f884e80cf082403c8067133225ac14288810b1206bc085884f0c5e2aec0d381df1796172c268829680cf08240158401176618141458857109e07e402fcbe714ca2aec27584ed0c0a142402f8067041a15b40d980a680f3082401589f7133a25bc5d98581050a06cc51c8857109e18bc1bb837515e6299455d807880f701ec00082f9186d020e4fb89b112de160407b407b80221d4403d83fd1dc101ee37b802b03d600447458f431a720a2a008c011007f0b4407c401181060e444558009000200ac01f807b13ba27841508995050a042c04c8045114a28744288ae303a6011c3e981490fde14d406d84c500220294046407b82de00fe041839111560024015803f13ba26a403d89e0807f002401584a3138600fc5f189be810722ac00481dd005607ac041827101f2043c08f857d0516024434440839156020c04a816f12fd02564558083005604540f58009061e077404a88a5195227744f082a1132a0a2c344828506ea0da44288857109e042c5718be71576074c050841d063a09d2050c0fd0a2a04bc32a4095915605bc041409190ae213c0fc8be71576142403340838056) (ReplayFast.packedGroup 6 0x2aec428836f000a1e72015c00f005600044d685810afa25842d289b08057003c344885115c6269404c8429066600ac00082ef05e20aac11a8e0c8023135c19e8354801f003c008810f01560334019813c801f004400789bd0002129c010894e801f004400789fd136e268c019c52b0af20a340e7400f8022003c017c001137e129c0108950801f00bc2bc868910a22c545aa800e805f0044015c001134a129c0108946802300ac09180110002033408785790d12213c55d80e5005e09c45d2818d03560da4512402f80020bbc16281c6805700040088505006600ac4f489f3135622a44de868910ae213c5328abb19f200d44f68f3b00fa0a2c0cf836906e600bc512403580020bbc1628cfa805f130c0d5824c80570044019802b135a00bc4fe403380020bbc0398d7f058a0642017c9bf115a1a24017809113ed00be00082ef058a3c02015c00105de004428285790d12214458a8b55005e27244db802b0b8a282c1628ef6805714ac2bc868910a22c547678297098a00aa018c5c311c6186c33c402f8af21a244288b1516aa0044017800f00020bbc15c8961058a081c53b8039018e05fc68d83dd1dba28b2017c5790d12214458a8b550022003c017402b8af21a244288b150a562b8c04b884f052e02d46bd833d005617e2017c2b902aa26ba008c03f1c2e156c0698d7f1f8e214458a8b5500220a7a015c3e1052203ba008c249001f013c04c4009852a0002001cdd900310006000800301060022000c001000600240078011001e000c017807f02860384015811704b218140018009001e096416a80ed02260b5c04c825b01ea131419c8047110500be015800100060024007814f005d0046810801a80030044018800f00020044015800300120fac04e4031800618cc004402f8dee0512008c0030012004400780f51bca003c1d34011801e038400780f504b2000c00480ed0132050402083a48007003c00d80110006189c696800080470d2463d40038022000c00780228007003c00d8003006601ac0078011070a02640898141097e03b401886f703ae00bc038403380d6000c00883850186362412840038132003c07a8113028212fc01580e1022e03b409f825b02e20a1c04f8339040a017c561886710c2053441d84a5014a14c429987af01c6051c12f878d0006050c2008187009a07bc0e480f10b09000e007813f01c214cc29882690eee097c08980ed013e20ec0a0802b022e0774455800301ba04dc110821b1aca3afc23a836c805f30f40be83330351008e55a801a8023003c12c80110002026401181130b1e0fd459580f502ea15c430184c507d201c47e48d8514fa170c01b402380020044015800f04b203b40a2825b0226027c3d2859107d604dc01d808b124d0046015800f022e038400884010286008c07a81790a6a03b404c8033026e00bc00d403384b2181409f8113050a06cc0d7814d054e089c298853306ee00cc277819904721f6c03d80fe8067044c26282590c0a04fc0cf81d5017a21d419f85cb064e052462e823e805f00ac1bf8071151a30f473f8d1904f10046011800f0056045c070801101da00cc07a80e3013202a40ee82590c0a141409f811305ae04dc142814d005e13bc2788063032a083411c876f0e5e03fc0a9803510ce21843ad81e1016e0352031c1b906ea089a019c00f005605e40438010805f044c262814d04b2181409f819f03aa02f443a8873067e172c64881bb029200bc1ef808c8047003c12c802b022e038430280ed0226051412d809f007621cc09b803303190046007814100220004809800f0226096404c8d6b004500de1b48f90802301ac015800f0022051408b80e10802050c12c8605000214d40a080ed027e044c01886f7026e06cc0d7822706ee03d40a681b30c0a00dc43a8873175e2b8c0d68ad703a604ac298832700c500de3028277006e083407f87d900f7219c5d781f4802300440354063899a181403185cb08ee084a031c0fd029200dc62e823f10e9017e143833904810046187800f0282044c07a84cd04b200ac08b80e10c0a045400080ed1156066c09b803b04b6004420e85cb00ae3e440ae8369047500460078113027e03b4015811704b2050400080e101ea00c445581370022181401d825b033616a40a6830f0196133408a805f10c22aec0c6803706d203f411d833f02ba09bc02b8313003605fc2b7405f829a133430281d301fe2f0c0778649006e21d45db805f0b36078c27581f303720dd415f405f89da049406f4037834e00da008c14d099a07743028011107621cc0e482c10142173419f8c47044209ba008c14d099a181429a8ae303a603fc095814918ba004401b8875175e298c0d8823f0a620c9a01bc2c104ee08e2008c0370b520c3c1bb82270356064a007c00f0022176c03d40118022048c05f81c680270dcc10540118056003c008800900260ff4031898d0dee01e413989788027003c1f58000802301ec0078001012a030405f8099002222444c6805f00722574440807d12f226142c78d2d02ae0a4c7f882111b0a3fca008c099017e030404a810500be107c2a182850d12042c428884f15c62c5c55d8a3703a6004c160827f002103060158eff017f00ac007800100f60584795858f1a5a0fd40ba80231fe23e8c1f4821f034a0aba03dc03f00f601aa05dca610192)))) (q (q (ReplayFast.packedGroup 6 0x2004c009068501b66c9800080d33ad400040639246000202fc06900010176004845880ab1964000405396820002024cb1b0001010e177800080830aac000403f855a000201bc347000100b60cb800080430c0c0004019860a0002009c9630b0226fa007c169047100160008003000a0f5c038400580060014020800f00020c141a38adb070a33ac117825505660f140578358801f00040208003001e0bd4010400f800200140208003022a02cc0008305068e0dfc1e3825505950016000800306161bdc0104003800a000c009800f151e017c00080050026000c0078a8f071600e416a80190dea0b4c2ed807506f602241e38d9309123b74205401980d6003e000800f0085004e0028041002601ac000805d1b2612241f48c5105f6012436a874e80270004002809900060064020807d00c613140098e3900aa00b474885c50192070c2538867156a30344a2828d037500b601380048033001400182d500a5003e0008933000b000400182d5000a00dc0008021001e01b401f400f801e01e4002400f80da0004002802d001e000c16a81eb022a00cc1ce800118c203146de823506d20aac1f48b570666154427182ce800b0004016800f0006001403081c300750016000802100da01ac000802d004201a40628dbd16ae119c2378d91054a001400c403b80763e3c17480d6805b0af4001808b00fe00b2009c013000501fe000819d05aa008453b402d8002022c0078003005a01fa045c0010116067400182d5115629da045c055001e01b4043c26b094e085a041c0010b520ffa03fc22505c209aa02ac04100d5003e007811900020154059407d827a0b840964055801e000c16a82610c3e0a9201dc0ad05d204b2007c00f000600ec09682e9015a0b8409e828105aa015438481b50052186c00c4055801e08a401dc00f0002112c10040118002364c7788ee91c8a099c0f4400f8002000c02a801100aa003c00182d5007601ee000806d007204ec76e8a2d090a1c245f0844f2066409c635807080c325d4174895a80ab0004007800305aa169402a809900c23ac4031806f898a0a04384848f005204ec2e780310c0602f47c884e306d20bac5f0406393220b844a44061800205847a784ab00c2052c1cf8d93091a222c0f3406180020f042554055801e000c16a802f80da06440004013928e0b844c7400f801e004a008c021151d003e069800f005e01aa007c06b000b000400182d500d22da40628dbd046a2d5c2ad836908ce11bc15584e31b220ccc13e8f948007001400180550022011400c400380220334007811f1432213c428800500aa18cc001800100220014021812d07ea28dc3d880ab027a0a340668099034206c414c80190a5a2a943138fd310be03e40d58687081e2a6459e85bb016e0dac15184390776015c09181fd0432105a001c59d0005015600880e50156001402a858f00c204f40f8828d07ea34b42b886030356089a030c00500f20156008800f023e03940558005019a28644278abb146e018409e879d00aa249a030c011000a0064091824b02710156301831e809b131408e404795de0002022c0010b1e189c1638c850d1a15ac5da83f3048500460008005008a18cc0084045800200140088001000a011c0228643038600047c682ef0b1e074475a83f30305011e00080050022001400780450132170c367816d0d120a5c42884c5162a3fd402340458002001402281c2808f272402689a4808b0004007800500420c140168045008e05b447180990d120a5c26289af113a2724026c07d1385011e000858f1fca3ab42a5404580de0012007c001000a003c008c0430385003e8178005801e01340308004801f01340028ab5001e001402a804700be02644d78fcb0d12011442887ef15c6240c4e084c502d600440a4895313ea266c146809b0119003e0078047056d017e00082ef186d0156007804d000a01cc344885115c6026455a8d79053501463448ae503d901360358047800a00046f28042808300b4000402f800200bc021400f804e0016000800f000a043c0728099008209c408f857d051607fc0f8804701f10106002800f007e005c00c4005800a00d64e481eb0002112c77b402f80020bbc2d08350800b000400780050aea00d4020844b005e00041778392808300140938035800200142ba800f0b4a00d40108039002603a424780170526103402681a50a8e04847184035800200142ba800f0b4a00ec179806a805f00bc015c57d056d004e0598000800b00ac3448851109e2b8c55d8a370132004c01a8041046213bc028828d0f3a0a2458980051a3e07cc10680cf016e146c046811a80a3225403e899c80830004007802b0d12213c55d8099006a011c020404f8002011e177806d006d010608a804106d2011c1b7823109ce2652023c00105de00cc1ce8055144a319456980c714ee058c0ce8d6c80831e1456a8ca8806b000404c8689109e28dc4288ae3001e169401a803b008200e40238d61002e170c026c7090b42123c1e984f9081609ec2364047937e39ac78e40178b4204ec00b404180020c14162403b80020bbc1628037924601c201ac00110a22b8c05980010b4a0bbc01a89c108520ccc0e082aa806b000405d85c30b4a01ac00082ef16d236f411a8619065e0aaa019c00105de01441ad8efd05e24002002c84f146e) (ReplayFast.packedGroup 5 0x54001803702ee00e400d813b091e00dc384809d007a06f40058527001a0fc40af8057088228b200ac0030076006a008c0030022050c12d800101c2024c2958259002a04dc1b781b304ba0b5416e808e802b010c03d40118006000407080030e12096400a801f09c600a42e78be1088a004200fc003012614ac0fd860300510056010802e8003001400780030132024c12c80e10c82050425f84e700020c5c01b80f501621fb4430880f17863bbc21485d10012041c084810300d6143424c818b0dee14e43d8813700ee21cc0d382b08003000c04c814104b2139c009808101a601ac021805f00ca00040488619008205ec0238a328027000c00d400f800604fa002c113000700c40078003000a00ac03c400f801e000c009800502b601e2007c00f014a00fc00780a51381003e001806f0af201e2001c003001e02e402d400f800a00540078025000a000c02a8049151d003e002807d006a0264026801f0d12213c55d88510f622b8c3f78025000a000c18b805500a213142148d6102d601840958a3500ba0424253810300f212644a28d9505160b041bb800e80a31a244278abb138626fc44e89911a3e28d414582c106ee01441064061800a0ada028c963132200144a48689109e28dc42b8a651d5e2bd453185650a62095c05b855c809b0144012804d007d014601289c1009b0014001804d0bc201c46c2806300ea0b2461e404d80e206040548435198100fe253803e8093000c01b80050cce026a00fc01f004900fe0028952803f0014001801f00d500ee384809d006e00840244025804a001400a4025804a00c6002807c804b00fc01d80030062009404c88e3000a2a3c14e84bf0172277a01dc0310006001401b807f070a3d1c0118c3d014500c601f8003062e00c44718c0d009a27ac01d8051053a3f1c0868851162a2b8c5aa8097085a002201dc00500760182026c0990062238c01f800500d600d44e08cf3009900c60028031010d01e60028f0c80df00147814031807e016c018804d800a3f1c16a807b151d00c60018037007e016c01e8709009a0274002885115c6032409d848f0c36002c018852702220efc03c405b800a01aa026c0990976013438481bc80b3016c046403f80b2000c0028037004201fc7a3803e80b3000c06d8021000a026403584a712b601bc135404980920a0402c815f0bba0b3204ec381041e0272055c4f106ee0562000c235000102a67dd8000814b2d4400040a383120002050c3d70001027e1ce8000813b33ac000409b99a2000204ac703000102461928000811b028c000408b858e000203fcadb000101f60e1800080f321bc00040759496)) (q (ReplayFast.packedGroup 4 0x147fd8816800f000c00d800700122ad4035800d0bc2178c034400d803201c401680a900820fa4036400780060384049800d0012003c002800b000604dc04c8ab50282001c07a400d8012010c61b800b0002000c0028009013240840a084bf0716014c070809300e614ac0ec83dd001a022406280c700723624371849f0811003603380098006006c005800100060014070800d026e05e404181430366100404c80f5098a096430280091ac202f47c8886709de13c41ba8baf014e0832004c0050016000c000800901c205e404184010286026407a84c5001a04dc12c86050b8617342e58011013a40cc00a80e300720b7400f8875002e0fa4244804b191e101200fc00b0006050c0d98401176e2ebc56b856507da109c2ae40178016003c30282c1095a063405583690472008c79a80fc802b028403840118006002c002800f0b96173409b81b30c0a096c0428c9f170e0a9c43a8873067a14c45d787b101fa15943eb828e801b00040018009009e05e2004c0010016001400180e104b218140bc81410132139c25f8b5d033e170c2e685cb10ea21cc5d787b10506050c2008bd3035a002c00786050316040c004831909620c6c29882528017000400181168003000c07580270006006c0008017000216843c3808b00d201aa000c0010022) (q (ReplayFast.packedGroup 3 0x1400080070006002404985c501320504006800f03ee189c1fa8fd310be1a1c20785bb06620a8c21c84e300ae28cc6ed823d07560102007c633000d0026005800f000a000c00380f5013200440a0800904b2024c0068143006e005408084e3161601c468880590e26011c07d40158496001a008c003001600140078259012600340a184e7020203d2004c0010016000c0078005000e096407a80930b8a02646b088610ece2aec433825b001a05b40a18011026e02141b7800911f61e7413681cd003a180c6ca8fd3081e3642008c0070006002c007800501ea024c0068143049605042738100801b0af400340098016) (ReplayFast.packedGroup 2 0x98001006e002403880950142039a000c00700120114001825b04b2000409b809906de000c00280f5098a001c00280090b1e34b415486030a96170c7c84001802a000408a8001000e0024019809f15620ed2004c009001e001c0058009001a00dc04e8385048a2cc461e88928017001c0048aa50016)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h96 h100 h105 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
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
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1003,(R Z4159 u53 53),Z1003,Z1003⟩,(R u100 Z1837 100),Z2805⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3898,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1207 96),Z2040,(R u57 Z2925 57)⟩,⟨⟨(R u6 Z638 6),Z3977,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1411,(R u107 Z2427 107),(R u96 Z3306 96)⟩,⟨⟨Z847,Z4056,Z847,Z847⟩,(R u96 Z1562 96),Z2656,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),(R u6 Z1912 6),Z2839⟩,⟨⟨Z425,(R Z3921 u109 109),Z425,Z425⟩,(R Z1292 u58 58),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u57 Z3124 57)⟩,⟨⟨(R u70 Z677 70),Z3999,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1451,(R Z2483 u108 108),Z3333⟩,⟨⟨Z892,Z4075,Z892,Z892⟩,(R u96 Z1614 96),(R u100 Z2685 100),Z3570⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3830,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,(R u70 Z1949 70),Z2859⟩,⟨⟨Z506,Z3937,Z506,Z506⟩,(R Z1345 u59 59),Z2333,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z723 71),Z4015,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,(R Z2565 u58 58),Z3385⟩,⟨⟨Z925,(R (R Z4118 u53 53) u106 106),Z925,Z925⟩,(R u96 Z1631 96),(R (R Z2752 u113 113) u125 125),Z3610⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3873,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),(R u71 Z1993 71),Z2894⟩,⟨⟨(R Z575 u108 108),(R Z3961 u109 109),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1385,(R (R Z2380 u106 106) u109 109),(R Z3261 u125 125)⟩,⟨⟨(R u96 Z784 96),Z4034,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1523 96),(R Z2616 u59 59),Z3443⟩,⟨⟨Z955,Z4143,Z955,Z955⟩,Z1701,Z2785,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,Z4163,Z1039,Z1039⟩,(R (R u100 Z1849 100) u108 108),Z2813⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3903,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1225 57),(R u100 Z2048 100),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3981,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R u44 Z2440 44),(R u96 Z3310 96)⟩,⟨⟨Z858,Z4060,Z858,Z858⟩,(R u96 Z1566 96),Z2665,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),(R u6 Z1920 6),Z2844⟩,⟨⟨Z437,Z3925,Z437,Z437⟩,Z1307,(R u44 Z2242 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4003,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2487 u108 108),Z3341⟩,⟨⟨Z897,Z4082,Z897,Z897⟩,(R u96 Z1619 96),(R u100 Z2689 100),Z3577⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3839,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1120 7),(R u7 Z1962 7),Z2871⟩,⟨⟨(R Z521 u73 73),Z3942,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1353,Z2339,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),(R Z4021 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1509 96),(R (R Z2588 u113 113) u122 122),Z3403⟩,⟨⟨Z933,(R Z4122 u106 106),Z933,Z933⟩,(R u96 Z1636 96),Z2766,Z3620⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3877,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1158,(R u71 Z2000 71),Z2899⟩,⟨⟨(R Z579 u108 108),Z3965,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1395,Z2386,(R u96 Z3294 96)⟩,⟨⟨(R u1 Z798 1),Z4041,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2627,Z3465⟩,⟨⟨Z966,Z4147,Z966,Z966⟩,(R u100 Z1731 100),Z2790,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3759,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1048,Z4167,Z1048,Z1048⟩,Z1857,Z2824⟩,⟨⟨(R u1 Z373 1),Z3907,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),Z2061,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3985,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1419 96),Z2464,Z3319⟩,⟨⟨Z873,(R Z4066 u106 106),Z873,Z873⟩,Z1571,Z2677,Z3545⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,(R u70 Z1091 70),(R u6 Z1925 6),Z2849⟩,⟨⟨(R (R Z469 u73 73) u106 106),(R Z3929 u53 53),(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R (R Z1320 u89 89) u122 122),Z2280,Z3198⟩,⟨⟨(R u7 Z703 7),Z4007,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2502 57),Z3372⟩,⟨⟨Z905,Z4086,Z905,Z905⟩,(R u96 Z1623 96),(R u100 Z2693 100),Z3591⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3859,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u7 Z1971 7),Z2882⟩,⟨⟨(R u44 Z542 44),Z3946,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1373 u123 123),Z2343,(R Z3237 u59 59)⟩,⟨⟨(R Z760 u32 32),Z4026,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1513,(R (R Z2592 u113 113) u122 122),Z3415⟩,⟨⟨Z942,(R (R Z4135 u53 53) u109 109),Z942,Z942⟩,(R u1 Z1644 1),Z2771,Z3639⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3881,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1184 u32 32),Z2005,Z2904⟩,⟨⟨Z596,(R Z3969 u53 53),Z596,Z596⟩,Z1403,Z2398,Z3298⟩,⟨⟨(R u1 Z806 1),Z4045,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1549,(R (R Z2644 u113 113) u123 123),Z3488⟩,⟨⟨Z975,Z4151,Z975,Z975⟩,(R u107 (R u100 Z1777 100) 107),Z2794,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3775,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1057,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2835⟩,⟨⟨(R u1 Z385 1),Z3911,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1277,(R (R Z2142 u41 41) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u70 Z670 70),(R Z3993 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2471,Z3325⟩,⟨⟨Z882,Z4071,Z882,Z882⟩,Z1576,(R u100 Z2681 100),Z3563⟩⟩,⟨⟨⟨Z188,Z3826,Z188,Z188⟩,(R u70 Z1099 70),(R u70 Z1941 70),Z2855⟩,⟨⟨Z480,Z3933,Z480,Z480⟩,Z1328,(R Z2302 u41 41),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4011,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1488,Z2553,Z3378⟩,⟨⟨Z916,(R (R Z4114 u106 106) u109 109),Z916,Z916⟩,(R u96 Z1627 96),(R (R Z2747 u113 113) u125 125),Z3602⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3863,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2887⟩,⟨⟨Z555,Z3950,Z555,Z555⟩,Z1378,Z2351,Z3257⟩,⟨⟨Z772,Z4030,Z772,Z772⟩,(R u96 Z1518 96),Z2601,Z3427⟩,⟨⟨Z949,(R Z4139 u109 109),Z949,Z949⟩,(R u1 Z1656 1),Z2781,Z3645⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3885,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1196,(R Z2033 u36 36),Z2909⟩,⟨⟨Z609,Z3973,Z609,Z609⟩,(R u96 Z1407 96),(R u107 Z2415 107),Z3302⟩,⟨⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1555 u32 32),Z2649,Z3500⟩,⟨⟨Z998,Z4155,Z998,Z998⟩,(R u100 Z1828 100),Z2801,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3737,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1004,(R Z4160 u53 53),Z1004,Z1004⟩,(R (R u100 Z1846 100) u108 108),Z2806⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3900,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1212,(R u100 Z2042 100),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z641 6),Z3978,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1412 96),(R Z2432 u109 109),Z3307⟩,⟨⟨Z849,Z4057,Z849,Z849⟩,(R u96 Z1563 96),Z2658,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R u6 Z1914 6),Z2840⟩,⟨⟨Z427,(R Z3922 u109 109),Z427,Z427⟩,(R Z1293 u58 58),(R u44 Z2235 44),Z3158⟩,⟨⟨(R u70 Z679 70),Z4000,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1453,(R Z2484 u108 108),Z3335⟩,⟨⟨Z894,Z4076,Z894,Z894⟩,(R u96 Z1615 96),Z2686,Z3572⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3833,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1110,(R u70 Z1950 70),Z2860⟩,⟨⟨(R u107 Z507 107),Z3938,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1346 u59 59),Z2334,Z3211⟩,⟨⟨(R u71 Z726 71),Z4016,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1502 u32 32),(R Z2567 u58 58),Z3386⟩,⟨⟨Z926,(R Z4119 u106 106),Z926,Z926⟩,(R u96 Z1633 96),Z2753,Z3611⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3874,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1153 71),(R u71 Z1994 71),Z2895⟩,⟨⟨(R Z576 u108 108),(R Z3962 u109 109),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1389,Z2382,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z787,(R Z4037 u106 106),Z787,Z787⟩,Z1525,(R Z2618 u59 59),Z3446⟩,⟨⟨Z956,Z4144,Z956,Z956⟩,Z1710,Z2786,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,Z4164,Z1041,Z1041⟩,(R (R u100 Z1850 100) u108 108),Z2814⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3904,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1226 57),(R u100 Z2049 100),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3982,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R u44 Z2446 44),Z3311⟩,⟨⟨Z860,Z4061,Z860,Z860⟩,(R u96 Z1567 96),Z2674,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1077 6),(R u6 Z1921 6),Z2845⟩,⟨⟨Z440,Z3926,Z440,Z440⟩,(R (R Z1317 u89 89) u122 122),(R u44 (R (R Z2245 u36 36) u43 43) 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4004,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2490 57),Z3351⟩,⟨⟨Z898,Z4083,Z898,Z898⟩,(R u96 Z1620 96),(R u100 Z2690 100),Z3579⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3841,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),(R u7 Z1965 7),Z2875⟩,⟨⟨Z527,Z3943,Z527,Z527⟩,(R (R Z1370 u89 89) u123 123),Z2340,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),(R Z4023 u109 109),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1510 96),(R (R Z2589 u113 113) u122 122),Z3410⟩,⟨⟨Z935,(R Z4132 u109 109),Z935,Z935⟩,(R u96 Z1637 96),Z2767,Z3632⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3878,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1163,(R u71 Z2002 71),Z2900⟩,⟨⟨Z580,Z3966,Z580,Z580⟩,(R Z1398 u32 32),Z2390,Z3295⟩,⟨⟨(R u1 Z800 1),Z4042,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1545,(R (R Z2641 u113 113) u123 123),Z3469⟩,⟨⟨Z972,(R Z4148 u53 53),Z972,Z972⟩,(R (R Z1744 u97 97) u106 106),Z2791,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3761,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1051 u69 69),Z1863,(R Z2829 u53 53)⟩,⟨⟨(R u1 Z376 1),Z3908,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1235 57),(R u44 Z2128 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3986,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1420 96),Z2465,Z3320⟩,⟨⟨Z875,(R Z4068 u109 109),Z875,Z875⟩,Z1572,Z2678,Z3546⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u70 Z1093 70),(R u70 Z1935 70),Z2850⟩,⟨⟨(R (R Z472 u73 73) u106 106),(R Z3930 u53 53),(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R Z1321 u122 122),(R Z2297 u41 41),Z3200⟩,⟨⟨(R u7 Z704 7),Z4008,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R u57 Z2503 57),Z3373⟩,⟨⟨Z907,Z4087,Z907,Z907⟩,(R u96 Z1624 96),Z2695,Z3593⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3860,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u7 Z1974 7),(R Z2883 u64 64)⟩,⟨⟨(R u44 Z545 44),Z3947,(R u44 Z545 44),(R u44 Z545 44)⟩,(R (R Z1374 u89 89) u123 123),Z2345,Z3245⟩,⟨⟨(R Z763 u32 32),(R Z4027 u53 53),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1514,(R Z2593 u122 122),Z3417⟩,⟨⟨Z945,(R Z4136 u109 109),Z945,Z945⟩,(R u1 Z1647 1),(R Z2776 u53 53),Z3641⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3882,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1187 u32 32),Z2011,Z2906⟩,⟨⟨Z599,(R Z3970 u53 53),Z599,Z599⟩,Z1404,(R Z2404 u43 43),(R u96 Z3299 96)⟩,⟨⟨(R u1 Z808 1),Z4046,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1550,(R (R Z2646 u113 113) u123 123),Z3489⟩,⟨⟨Z976,Z4152,Z976,Z976⟩,(R u100 Z1778 100),Z2796,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3776,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),(R (R (R Z1903 u69 69) u97 97) u109 109),Z2836⟩,⟨⟨(R Z391 u41 41),Z3912,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1280,(R u107 (R u105 Z2207 105) 107),(R u57 Z3112 57)⟩,⟨⟨(R u70 Z673 70),(R Z3994 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,Z2475,Z3327⟩,⟨⟨Z884,(R Z4072 u53 53),Z884,Z884⟩,Z1578,Z2682,Z3564⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3827,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),(R u70 Z1944 70),Z2856⟩,⟨⟨(R Z496 u43 43),Z3934,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1333,Z2329,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4012,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1490,Z2560,Z3380⟩,⟨⟨Z919,(R Z4115 u106 106),Z919,Z919⟩,(R u96 Z1628 96),(R (R Z2748 u113 113) u125 125),Z3603⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3864,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),Z1979,Z2888⟩,⟨⟨Z558,Z3951,Z558,Z558⟩,Z1379,Z2369,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u96 Z775 96),Z4031,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1519 96),Z2607,Z3434⟩,⟨⟨Z950,Z4140,Z950,Z950⟩,(R u1 Z1659 1),Z2782,Z3651⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3886,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1198 96),(R Z2034 u36 36),Z2910⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3974,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R u96 Z1408 96),Z2416,(R u96 Z3303 96)⟩,⟨⟨(R u65 Z830 65),(R Z4052 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1556 u32 32),Z2651,Z3501⟩,⟨⟨Z999,Z4156,Z999,Z999⟩,(R u100 Z1831 100),Z2802,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1009,(R Z4161 u53 53),Z1009,Z1009⟩,(R (R u100 Z1847 100) u108 108),Z2811⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1220 57),(R u100 Z2043 100),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3979,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1413 96),Z2435,(R u96 Z3308 96)⟩,⟨⟨Z854,(R Z4058 u53 53),Z854,Z854⟩,(R u96 Z1564 96),Z2660,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1915 6),Z2841⟩,⟨⟨Z431,Z3923,Z431,Z431⟩,(R Z1294 u58 58),(R u44 Z2236 44),Z3178⟩,⟨⟨(R u7 Z691 7),Z4001,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1454,Z2485,Z3337⟩,⟨⟨Z895,(R Z4079 u106 106),Z895,Z895⟩,(R u96 Z1616 96),(R u100 Z2687 100),Z3574⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3835,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1116 7),(R u70 Z1951 70),Z2863⟩,⟨⟨(R u107 Z510 107),Z3939,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1347 u59 59),Z2335,Z3227⟩,⟨⟨(R u71 Z727 71),Z4017,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1505 u32 32),Z2583,Z3388⟩,⟨⟨Z928,(R Z4120 u106 106),Z928,Z928⟩,(R u96 Z1634 96),Z2764,Z3612⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3875,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),(R u71 Z1997 71),Z2896⟩,⟨⟨(R Z577 u108 108),Z3963,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1390,Z2384,Z3291⟩,⟨⟨Z792,(R Z4039 u109 109),Z792,Z792⟩,Z1526,(R Z2619 u59 59),Z3454⟩,⟨⟨Z962,Z4145,Z962,Z962⟩,(R Z1715 u36 36),Z2787,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3757,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z1043,Z4165,Z1043,Z1043⟩,(R (R u100 Z1851 100) u108 108),Z2815⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3905,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1229 57),Z2051,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3983,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R Z2459 u64 64),Z3317⟩,⟨⟨Z863,Z4062,Z863,Z863⟩,(R u96 Z1569 96),Z2675,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),(R u6 Z1923 6),Z2846⟩,⟨⟨Z443,Z3927,Z443,Z443⟩,(R (R Z1318 u89 89) u122 122),(R u44 (R (R Z2247 u36 36) u43 43) 44),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z700 7),(R Z4005 u53 53),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),(R u57 Z2496 57),Z3352⟩,⟨⟨Z902,Z4084,Z902,Z902⟩,(R u96 Z1621 96),Z2691,Z3581⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3854,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1126 7),(R u7 Z1967 7),(R Z2880 u64 64)⟩,⟨⟨(R u44 Z531 44),Z3944,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1371 u89 89) u123 123),Z2341,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z735,Z4024,Z735,Z735⟩,(R u96 Z1511 96),(R Z2590 u113 113),Z3412⟩,⟨⟨Z937,(R Z4133 u109 109),Z937,Z937⟩,(R u96 Z1638 96),Z2768,Z3633⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3879,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1170,(R u71 Z2003 71),Z2901⟩,⟨⟨Z586,Z3967,Z586,Z586⟩,(R Z1400 u32 32),Z2392,Z3296⟩,⟨⟨(R u1 Z802 1),(R Z4043 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1546,(R (R Z2642 u113 113) u123 123),Z3470⟩,⟨⟨Z973,Z4149,Z973,Z973⟩,Z1746,Z2792,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3762,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1053 u69 69),(R (R Z1875 u5 5) u53 53),Z2833⟩,⟨⟨(R u1 Z379 1),Z3909,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R u44 Z2130 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3987,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,Z2469,Z3321⟩,⟨⟨Z876,Z4069,Z876,Z876⟩,Z1573,(R u100 Z2679 100),Z3547⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3824,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u70 Z1095 70),(R u70 Z1938 70),Z2853⟩,⟨⟨Z474,Z3931,Z474,Z474⟩,Z1322,(R Z2299 u41 41),Z3204⟩,⟨⟨(R u7 Z706 7),Z4009,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2541,Z3375⟩,⟨⟨Z911,Z4088,Z911,Z911⟩,(R u96 Z1625 96),Z2729,Z3596⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3861,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u7 Z1976 7),(R Z2884 u64 64)⟩,⟨⟨Z548,Z3948,Z548,Z548⟩,Z1375,Z2346,Z3246⟩,⟨⟨(R u96 Z768 96),Z4028,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1516,Z2594,Z3422⟩,⟨⟨Z947,(R Z4137 u109 109),Z947,Z947⟩,(R u1 Z1650 1),(R Z2777 u53 53),Z3642⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3883,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1189 u32 32),Z2019,Z2907⟩,⟨⟨(R Z601 u5 5),Z3971,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,(R u107 Z2413 107),(R u96 Z3300 96)⟩,⟨⟨(R u1 Z811 1),Z4047,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1552,Z2647,Z3491⟩,⟨⟨Z977,(R Z4153 u53 53),Z977,Z977⟩,(R u107 (R u100 Z1780 100) 107),Z2797,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3778,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1065 6),Z1905,Z2837⟩,⟨⟨Z421,(R Z3917 u106 106),Z421,Z421⟩,Z1281,(R u107 (R u105 Z2209 105) 107),(R u57 Z3117 57)⟩,⟨⟨(R u70 Z674 70),(R Z3997 u109 109),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1440,Z2476,Z3328⟩,⟨⟨Z886,Z4073,Z886,Z886⟩,Z1579,(R u100 Z2683 100),Z3566⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3828,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),(R u70 Z1946 70),Z2857⟩,⟨⟨(R Z498 u43 43),Z3935,(R Z498 u43 43),(R Z498 u43 43)⟩,Z1339,Z2330,(R Z3208 u125 125)⟩,⟨⟨(R u71 Z720 71),Z4013,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,(R Z2562 u58 58),Z3382⟩,⟨⟨Z921,(R Z4116 u106 106),Z921,Z921⟩,(R u96 Z1629 96),(R Z2750 u125 125),Z3606⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3866,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),(R u71 Z1988 71),Z2889⟩,⟨⟨Z564,(R Z3957 u106 106),Z564,Z564⟩,Z1383,Z2371,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u96 Z777 96),Z4032,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1520 96),Z2610,Z3437⟩,⟨⟨Z951,Z4141,Z951,Z951⟩,Z1693,Z2783,Z3661⟩⟩,⟨⟨⟨Z315,Z3895,Z315,Z315⟩,(R u96 Z1200 96),(R u100 Z2038 100),Z2911⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3975,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1409,Z2418,Z3304⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4054 u109 109),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1558 u32 32),Z2652,Z3505⟩,⟨⟨Z1001,Z4157,Z1001,Z1001⟩,(R u100 Z1832 100),Z2803,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3750,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4162,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1848 100),Z2812⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1223 57),Z2045,Z3052⟩,⟨⟨(R u6 Z647 6),Z3980,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1414 96),Z2437,(R u96 Z3309 96)⟩,⟨⟨Z856,Z4059,Z856,Z856⟩,(R u96 Z1565 96),Z2662,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u6 Z1918 6),Z2843⟩,⟨⟨Z433,Z3924,Z433,Z433⟩,(R Z1295 u58 58),(R u44 Z2239 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4002,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R Z2486 u108 108),Z3339⟩,⟨⟨Z896,(R Z4081 u109 109),Z896,Z896⟩,(R u96 Z1617 96),Z2688,Z3575⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3837,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1118 7),Z1958,Z2865⟩,⟨⟨(R u107 Z519 107),Z3940,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1348 u59 59),Z2337,Z3231⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1508 96),Z2586,Z3390⟩,⟨⟨Z929,(R Z4121 u106 106),Z929,Z929⟩,(R u96 Z1635 96),Z2765,Z3613⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3876,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),(R u71 Z1999 71),Z2898⟩,⟨⟨(R Z578 u108 108),Z3964,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1391,Z2385,Z3292⟩,⟨⟨(R u1 Z795 1),Z4040,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2626,Z3462⟩,⟨⟨Z964,Z4146,Z964,Z964⟩,(R Z1716 u36 36),Z2788,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z1045,Z4166,Z1045,Z1045⟩,Z1852,Z2823⟩,⟨⟨(R u1 Z370 1),Z3906,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1232 57),(R u100 Z2054 100),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z656,Z3984,Z656,Z656⟩,(R u96 Z1418 96),Z2463,Z3318⟩,⟨⟨Z868,Z4063,Z868,Z868⟩,(R u96 Z1570 96),(R u100 Z2676 100),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3816,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R u6 Z1924 6),Z2847⟩,⟨⟨Z459,Z3928,Z459,Z459⟩,(R (R Z1319 u89 89) u122 122),(R u44 (R (R Z2248 u36 36) u43 43) 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z701 7),(R Z4006 u53 53),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2497 57),Z3353⟩,⟨⟨Z903,(R Z4085 u53 53),Z903,Z903⟩,(R u96 Z1622 96),(R u100 Z2692 100),Z3589⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3858,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R u7 Z1968 7),(R Z2881 u64 64)⟩,⟨⟨(R u44 Z537 44),Z3945,(R u44 Z537 44),(R u44 Z537 44)⟩,(R (R Z1372 u89 89) u123 123),Z2342,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z746,Z4025,Z746,Z746⟩,Z1512,(R (R Z2591 u113 113) u122 122),Z3413⟩,⟨⟨Z939,(R Z4134 u109 109),Z939,Z939⟩,(R u96 Z1639 96),Z2770,Z3635⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3880,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1176,(R u71 Z2004 71),Z2903⟩,⟨⟨Z590,Z3968,Z590,Z590⟩,(R u96 Z1402 96),Z2396,(R u96 Z3297 96)⟩,⟨⟨(R u1 Z804 1),Z4044,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1547,(R Z2643 u113 113),Z3472⟩,⟨⟨Z974,Z4150,Z974,Z974⟩,(R (R Z1768 u36 36) u43 43),Z2793,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3763,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1054 u69 69),Z1881,Z2834⟩,⟨⟨(R u1 Z382 1),Z3910,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1275,(R u44 Z2132 44),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z668 70),Z3988,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2470,Z3323⟩,⟨⟨Z880,Z4070,Z880,Z880⟩,Z1575,Z2680,Z3550⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3825,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1097 70),(R u70 Z1940 70),Z2854⟩,⟨⟨Z477,Z3932,Z477,Z477⟩,Z1327,(R Z2301 u41 41),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z709,Z4010,Z709,Z709⟩,Z1487,Z2548,Z3376⟩,⟨⟨Z913,Z4089,Z913,Z913⟩,(R u96 Z1626 96),Z2730,Z3598⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3862,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R u7 Z1977 7),(R Z2885 u64 64)⟩,⟨⟨Z554,Z3949,Z554,Z554⟩,Z1377,Z2348,Z3247⟩,⟨⟨(R u96 Z771 96),Z4029,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1517,Z2595,Z3425⟩,⟨⟨Z948,(R Z4138 u109 109),Z948,Z948⟩,(R u1 Z1653 1),Z2780,Z3644⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3884,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1194 96),Z2025,Z2908⟩,⟨⟨(R Z602 u5 5),Z3972,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1406 96),(R u107 Z2414 107),Z3301⟩,⟨⟨(R u65 Z821 65),Z4048,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,Z2648,Z3495⟩,⟨⟨Z990,Z4154,Z990,Z990⟩,(R u107 Z1789 107),Z2800,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3780,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1067 6),(R u6 Z1909 6),Z2838⟩,⟨⟨Z424,(R Z3918 u106 106),Z424,Z424⟩,(R Z1291 u58 58),(R u107 Z2214 107),(R u57 Z3118 57)⟩,⟨⟨(R u70 Z676 70),(R Z3998 u109 109),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1450,(R Z2482 u108 108),Z3331⟩,⟨⟨Z889,Z4074,Z889,Z889⟩,Z1586,Z2684,Z3568⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3829,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),(R u70 Z1947 70),Z2858⟩,⟨⟨(R Z499 u43 43),Z3936,(R Z499 u43 43),(R Z499 u43 43)⟩,(R Z1344 u59 59),Z2332,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4014,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,(R Z2563 u58 58),Z3384⟩,⟨⟨Z924,(R Z4117 u106 106),Z924,Z924⟩,(R u96 Z1630 96),(R (R Z2751 u113 113) u125 125),Z3608⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3868,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1150 71),(R u71 Z1991 71),Z2890⟩,⟨⟨Z574,(R Z3958 u106 106),Z574,Z574⟩,Z1384,(R (R Z2377 u106 106) u109 109),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u96 Z781 96),Z4033,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1522 96),(R Z2615 u59 59),Z3441⟩,⟨⟨Z952,(R Z4142 u53 53),Z952,Z952⟩,Z1699,Z2784,Z3663⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3897,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1204 96),Z2039,(R u57 Z2923 57)⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,Z1410,(R u107 Z2425 107),(R u96 Z3305 96)⟩,⟨⟨Z845,Z4055,Z845,Z845⟩,(R u96 Z1561 96),Z2654,Z3508⟩,⟨⟨Z1002,(R Z4158 u53 53),Z1002,Z1002⟩,(R u100 Z1835 100),Z2804,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
