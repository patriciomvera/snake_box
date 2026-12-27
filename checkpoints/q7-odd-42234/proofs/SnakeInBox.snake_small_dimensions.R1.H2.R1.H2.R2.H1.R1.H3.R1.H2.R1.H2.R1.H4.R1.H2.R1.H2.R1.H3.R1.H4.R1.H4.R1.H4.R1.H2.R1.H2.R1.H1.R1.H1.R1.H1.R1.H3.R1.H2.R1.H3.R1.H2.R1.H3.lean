import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2388822 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 17249050865) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 17114325175) (lf 6241820701)) (node (node (lf 647175) (lf 3309887) (lf 647175) (lf 647175)) (lf 10994520702001000833058) (lf 127007486189767) (lf 7248560196)) (node (node (lf 30238247673875) (lf 15435874309) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 14832738507) (lf 7315742797)) (node (node (lf 2214830101) (lf 17046683665) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 120960776315076) (lf 9372026984762097385646))) (node (node (node (lf 73733) (lf 3178765) (lf 73733) (lf 73733)) (lf 30239321546787) (lf 12819243169) (lf 1826911)) (node (node (lf 270353) (lf 3342667) (lf 270353) (lf 270353)) (lf 3288703019) (lf 396360752573218824) (lf 131407277777063)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 6375989319) (lf 139104127639725)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (lf 34638576115755) (lf 1777753) (lf 8892402629997261095088))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 13624713411) (lf 1144036915530023070)) (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 88520954912905) (lf 15704342535) (lf 88520954912905) (lf 88520954912905)) (lf 12148170901) (lf 5436465225) (lf 69826572574799)) (node (node (lf 14966841503) (lf 131953475846196) (lf 14966841503) (lf 14966841503)) (lf 1532077) (lf 52233044189267) (lf 16577781943))) (node (node (node (lf 630829) (lf 3227943) (lf 630829) (lf 630829)) (lf 252227970163572744) (lf 117111747289283) (lf 811043)) (node (node (lf 46732801187861) (lf 10200743941) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 129207314800843) (lf 486447590205374506)) (node (node (lf 102815008792731) (lf 12482723857) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 5704933395) (lf 140203907735783)) (node (node (lf 3422871587) (lf 128655343566906) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 122060556427418) (lf 141304358887647)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020234789) (lf 138553095848026) (lf 3020234789) (lf 3020234789)) (lf 105015911309471) (lf 68725718556701)) (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (lf 129204361732267) (lf 15503843527) (lf 1892455)) (node (node (lf 87421443301523) (lf 16107044869) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 15906513101) (lf 8389533805)) (node (node (lf 10805813403) (lf 100065759117336) (lf 10805813403) (lf 10805813403)) (lf 11511025036863824265240) (lf 120960574849172) (lf 62129856716849))) (node (node (node (lf 1122437) (lf 3293453) (lf 1122437) (lf 1122437)) (lf 56628540153895) (lf 1450145) (lf 8523604047)) (node (node (lf 1319057) (lf 3162451) (lf 1319057) (lf 1319057)) (lf 7315267629) (lf 128107668906183) (lf 131407143526567)) (node (node (lf 2066179465188917542920) (lf 12214255623) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 1482805) (lf 14027448519) (lf 1135039063399415980)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 34088820293658) (lf 5973385289) (lf 811091))) (node (node (node (lf 79791760533807327459983364) (lf 3195163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875298467) (lf 1017924579749298371) (lf 6376005665)) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 58829979623499) (lf 131957033582760)) (node (node (lf 7969714099905612644488) (lf 16912449543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 2214846489) (lf 109963377180726) (lf 2214846489) (lf 2214846489)) (lf 12550840477) (lf 52232909905947) (lf 1024108))) (node (node (node (lf 1679505) (lf 3244331) (lf 1679505) (lf 1679505)) (lf 128105521160359) (lf 954873085387358340) (lf 7181459523)) (node (node (lf 99516071190675) (lf 12080021509) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 1679437) (lf 130307900334283)) (node (node (lf 120409073885339) (lf 14227767313) (lf 120409073885339) (lf 120409073885339)) (lf 135801968320663) (lf 1744981) (lf 140203907735727)) (node (node (lf 11208532131) (lf 116561655005256) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 1810525) (lf 140204310388927)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 138553901154406) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833775) (lf 121510733455517)) (node (node (lf 1433735) (lf 3211591) (lf 1433735) (lf 1433735)) (lf 102816082649251) (lf 40136939708425) (lf 60480052543526)) (node (node (lf 10671562903) (lf 17046683653) (lf 10671562903) (lf 10671562903)) (lf 3959840787) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 1319069) (lf 119856968712216) (lf 1319069) (lf 1319069)) (lf 12416639145) (lf 16577716423) (lf 62129655382064))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (lf 88858040197222780681601030) (lf 1597507) (lf 12913288357382577569822)) (node (node (lf 1543675923) (lf 3342685) (lf 1543675923) (lf 1543675923)) (lf 1417387) (lf 128107132035269) (lf 135805189808295)) (node (node (lf 3246879176145877762056) (lf 13422362631) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 31339638464533) (lf 14966972619) (lf 1957999)) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (lf 12819325083) (lf 729113) (lf 2023651))) (node (node (node (lf 7379382255801213173892) (lf 3211553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322021408760414342) (lf 5167947843) (lf 51683221241888)) (node (node (lf 29138736029715) (lf 57349) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 7969822190145161560200) (lf 10200743953) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307581975) (lf 114912858317001) (lf 69826438291503)) (node (node (lf 10805813401) (lf 128655075131446) (lf 10805813401) (lf 10805813401)) (lf 1482925) (lf 414381199000682522) (lf 16980484317))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (lf 8560081976655523119240) (lf 56629748359235) (lf 15504007331)) (node (node (lf 99516339658901) (lf 12482723845) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 5436448837) (lf 1071986469458690218)) (node (node (lf 120409073868947) (lf 15435874321) (lf 120409073868947) (lf 120409073868947)) (lf 9076626847213796245654) (lf 51132995510293) (lf 140203773485263)) (node (node (lf 11476983971) (lf 131954818023496) (lf 11476983971) (lf 11476983971)) (lf 11732412989545260630046) (lf 6241869853) (lf 1153061708850118846)))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 139653681234026) (lf 774711505958748292) (lf 774711505958748292)) (lf 1564849) (lf 139103053717661)) (node (node (lf 1695919) (lf 3162443) (lf 1695919) (lf 1695919)) (lf 837765199746654370) (lf 396360752573235268) (lf 128108608643271)) (node (node (lf 12282159251) (lf 1105937) (lf 12282159251) (lf 12282159251)) (lf 12148170915) (lf 6376005711) (lf 139104396091627)) (node (node (lf 1302559) (lf 138548666662936) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 122060287819926) (lf 141303419347153))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (lf 96218610196643) (lf 6644342851) (lf 140202699612367)) (node (node (lf 5570224147) (lf 3195245) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 128107668906121) (lf 9076843046387410583718)) (node (node (lf 88520954929289) (lf 14630469639) (lf 88520954929289) (lf 88520954929289)) (lf 29140413874196) (lf 16040845519) (lf 62129856929839)) (node (node (lf 12819095707) (lf 116560312827956) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 14564270233) (lf 17114783975))) (node (node (node (lf 630801) (lf 3227941) (lf 630801) (lf 630801)) (lf 2066251531580122365960) (lf 5704884293) (lf 1859683)) (node (node (lf 46732801122323) (lf 139269) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 129206375243971) (lf 61030076801099)) (node (node (lf 50031738740763) (lf 12080021521) (lf 50031738740763) (lf 50031738740763)) (lf 279253966913847318) (lf 941365585509941392) (lf 132507192090855)) (node (node (lf 2885984291) (lf 109963645616186) (lf 2885984291) (lf 2885984291)) (lf 2072733) (lf 121510733373595) (lf 8523726942))) (node (node (node (lf 253969) (lf 3277113) (lf 253969) (lf 253969)) (lf 1400875) (lf 12027736546106338197510) (lf 7315677253)) (node (node (lf 6641530511650192507012) (lf 14227767301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833321) (lf 7315497029) (lf 1941613)) (node (node (lf 1286173) (lf 16107044881) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 414379549934518292) (lf 9372026984762366017742)) (node (node (lf 15235113123) (lf 126458065109076) (lf 15235113123) (lf 15235113123)) (lf 12819325087) (lf 68725718605901) (lf 1148553160883421374))))) (node (node (node (node (node (lf 286739) (lf 141304291885296) (lf 286739) (lf 286739)) (node (lf 2751766563) (lf 126458467762266) (lf 2751766563) (lf 2751766563)) (lf 17114325167) (lf 8389369933)) (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (lf 10994736874783114616866) (lf 15503794375) (lf 7248560164)) (node (node (lf 30238650343447) (lf 15436128358) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 15906480331) (lf 7315742765)) (node (node (lf 6241394717) (lf 17046839422) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 990910679573102740) (lf 9372022478413690945710))) (node (node (node (lf 172037) (lf 3195149) (lf 172037) (lf 172037)) (lf 56627600613411) (lf 17248542897) (lf 6376087631)) (node (node (lf 401425) (lf 3178833) (lf 401425) (lf 401425)) (lf 3020251173) (lf 128106595147973) (lf 135805324288167)) (node (node (lf 18143619768329) (lf 11275395112) (lf 18143619768329) (lf 18143619768329)) (lf 12550824099) (lf 7449731143) (lf 139104396091597)) (node (node (lf 4228112411) (lf 109962437656616) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 5973385289) (lf 9445818464107209818288))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 15235326147) (lf 6376104025)) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 119307280490633) (lf 15704580202) (lf 119307280490633) (lf 119307280490633)) (lf 99517816152213) (lf 62127843434569) (lf 69826572574767)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1532061) (lf 52233044189259) (lf 2023607))) (node (node (node (lf 9887797121271134814212) (lf 3309863) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 97318121824421) (lf 117111747322053) (lf 7181492323)) (node (node (lf 83417800140907063963435012) (lf 10201636888) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 129207314768067) (lf 495454789460115498)) (node (node (lf 120407194837147) (lf 12483436602) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841239) (lf 6107586627) (lf 132507192058063)) (node (node (lf 3422904355) (lf 131953878499386) (lf 3422904355) (lf 3422904355)) (lf 34638576148527) (lf 999920078253801626) (lf 141304358887615)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 3557105701) (lf 139652607492186) (lf 3557105701) (lf 3557105701)) (lf 140200551866551) (lf 105181121517887267174711324)) (node (node (lf 1433745) (lf 3293509) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 8486430125394151096454) (lf 61029808365607)) (node (node (lf 100615582834835) (lf 16107217008) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 14832738501) (lf 7584194637)) (node (node (lf 10537361557) (lf 102264782405656) (lf 10537361557) (lf 10537361557)) (lf 12416639157) (lf 14967054535) (lf 62129789829200))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (lf 56628003266595) (lf 2105521) (lf 8523603999)) (node (node (lf 1450129) (lf 3277139) (lf 1450129) (lf 1450129)) (lf 7315234853) (lf 119310502125705) (lf 127008828350631)) (node (node (lf 3246879176145877778452) (lf 12214919222) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 31339638579237) (lf 14966989007) (lf 1080994218401956012)) (node (node (lf 6375858207) (lf 128654135607336) (lf 6375858207) (lf 6375858207)) (lf 34088820228122) (lf 5973385241) (lf 811059))) (node (node (node (lf 79791760605864921497911300) (lf 3244315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875364007) (lf 1613893) (lf 6241787937)) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 58829979639883) (lf 128108541313192)) (node (node (lf 7969822190145161576596) (lf 16912539772) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638441930791) (lf 7583965261) (lf 69826438324303)) (node (node (lf 2214830105) (lf 116560447045686) (lf 2214830105) (lf 2214830105)) (lf 16980074677) (lf 423388948615282762) (lf 1024092))) (node (node (node (lf 1286277) (lf 3309867) (lf 1286277) (lf 1286277)) (lf 128105521160357) (lf 954875284410613892) (lf 7181459491)) (node (node (lf 117108257235091) (lf 12080685108) (lf 117108257235091) (lf 117108257235091)) (lf 11216124826914795126800) (lf 5167996997) (lf 131407411962059)) (node (node (lf 102815008776339) (lf 14228267092) (lf 102815008776339) (lf 102815008776339)) (lf 7010591510958326464662) (lf 51132995625029) (lf 140203773485287)) (node (node (lf 11476967587) (lf 119860189937736) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 6241869909) (lf 140204310257855)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 139653412798566) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833759) (lf 139103053766861)) (node (node (lf 1695879) (lf 3227975) (lf 1695879) (lf 1695879)) (lf 129204361715875) (lf 44535120453641) (lf 495452590436827174)) (node (node (lf 12282175639) (lf 17046741118) (lf 12282175639) (lf 12282175639)) (lf 92484965266054652776169490) (lf 1695823) (lf 8389501005)) (node (node (lf 1286293) (lf 126454038577176) (lf 1286293) (lf 1286293)) (lf 12416639129) (lf 14966907031) (lf 132507192107185))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (lf 88859811084653856798556166) (lf 4765294659) (lf 14967070927)) (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 128107668906181) (lf 9076870068535266394310)) (node (node (lf 88520954929301) (lf 13422878792) (lf 88520954929301) (lf 88520954929301)) (lf 30789882757156) (lf 16040714443) (lf 62129856929895)) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (lf 12550824107) (lf 5973286937) (lf 2023603))) (node (node (node (lf 7379454313395251101828) (lf 3277089) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486322024707295297670) (lf 5704818755) (lf 51683221176352)) (node (node (lf 46730922074131) (lf 1105925) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 1269787) (lf 10201735192) (lf 1269787) (lf 1269787)) (lf 279253966913945638) (lf 132505178595533) (lf 110620845065368920025317422)) (node (node (lf 725166411895472272) (lf 131953610063926) (lf 725166411895472272) (lf 725166411895472272)) (lf 1482909) (lf 423388398255423514) (lf 140754468831452))) (node (node (node (lf 1679517) (lf 3244337) (lf 1679517) (lf 1679517)) (lf 8560118005452542083208) (lf 56630151028807) (lf 15772442819)) (node (node (lf 117108525703317) (lf 12483338298) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 6241787981) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 15436226662) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653869361651826838) (lf 414379549934633028) (lf 140203773485231)) (node (node (lf 12013854883) (lf 138551887888456) (lf 12013854883) (lf 12013854883)) (lf 11732696719070832476190) (lf 51133398294605) (lf 1153061708849987774)))) (node (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 138554572243056) (lf 810742502000967812) (lf 810742502000967812)) (lf 1564833) (lf 995415378645057692)) (node (node (lf 927837191354318982) (lf 3195211) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 3246987285079943315464) (lf 128108608643239)) (node (node (lf 12282224791) (lf 1187975) (lf 12282224791) (lf 12282224791)) (lf 12148170899) (lf 7449747535) (lf 132507057873101)) (node (node (lf 2214846487) (lf 139648178307096) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 135254830153878) (lf 141303419314353))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (lf 100616656707747) (lf 5033746499) (lf 140202699612319)) (node (node (lf 3422773267) (lf 3244397) (lf 3422773267) (lf 3422773267)) (lf 1941677) (lf 8560262142083443769540) (lf 9076870068535266164902)) (node (node (lf 119307817394327) (lf 14630838362) (lf 119307817394327) (lf 119307817394327)) (lf 30789882642452) (lf 8781650092566125297862) (lf 69826572574823)) (node (node (lf 14966579355) (lf 119858847760436) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 119311307448473) (lf 2089207))) (node (node (node (lf 368645) (lf 3309861) (lf 368645) (lf 368645)) (lf 252227970163589156) (lf 97926090784102505085681668) (lf 843875)) (node (node (lf 29139004497941) (lf 1187845) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 50031738707987) (lf 12080783412) (lf 50031738707987) (lf 50031738707987)) (lf 279253416822489110) (lf 1080978823360118928) (lf 140203907735787)) (node (node (lf 3422855203) (lf 116560715481146) (lf 3422855203) (lf 3422855203)) (lf 16980025517) (lf 122610245001371) (lf 8523726910))) (node (node (node (lf 385041) (lf 3211583) (lf 385041) (lf 385041)) (lf 58827831877675) (lf 13490512067) (lf 7315677221)) (node (node (lf 7822122132367603810436) (lf 14228168788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16174686381) (lf 7315628109) (lf 7584194667)) (node (node (lf 2214830107) (lf 16107315312) (lf 2214830107) (lf 2214830107)) (lf 3825655861) (lf 121510599237829) (lf 9372026984762366017710)) (node (node (lf 8338730055520019054755) (lf 128657088397396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325179) (lf 68725718605853) (lf 141304359002353))))) (node (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 3557072931) (lf 128657491050586) (lf 3557072931) (lf 3557072931)) (lf 17114325151) (lf 8389369885)) (node (node (lf 647199) (lf 3178821) (lf 647199) (lf 647199)) (lf 10994736881380318609451) (lf 13893165251) (lf 6577225764)) (node (node (lf 10256524826167014998022) (lf 15704342533) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187619) (lf 14027432133) (lf 68726792478797)) (node (node (lf 6241361941) (lf 92369177608216) (lf 6241361941) (lf 6241361941)) (lf 3825639449) (lf 120960776315028) (lf 1974385))) (node (node (node (lf 303109) (lf 3244301) (lf 303109) (lf 303109)) (lf 30239724216359) (lf 17248542881) (lf 8523604059)) (node (node (lf 663569) (lf 3211601) (lf 663569) (lf 663569)) (lf 7315234859) (lf 119311039013063) (lf 128108608413863)) (node (node (lf 18143619751945) (lf 12080021511) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 7449862223) (lf 139104396091565)) (node (node (lf 6375596059) (lf 116559507521576) (lf 6375596059) (lf 6375596059)) (lf 34638576050203) (lf 729173) (lf 9445818464106941382832))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (lf 100617059360931) (lf 13624729795) (lf 6376104017)) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 119309428007061) (lf 16107044871) (lf 119309428007061) (lf 119309428007061)) (lf 12416622741) (lf 7583965263) (lf 69826438324327)) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (lf 2072763) (lf 51133398278219) (lf 2072701))) (node (node (node (lf 1286289) (lf 3162411) (lf 1286289) (lf 1286289)) (lf 92919941079177) (lf 7822338331541218279556) (lf 6913024067)) (node (node (lf 83418980732527781374738436) (lf 11274616837) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 981897982156300482) (lf 131407546245347)) (node (node (lf 102814874558611) (lf 13422362641) (lf 102814874558611) (lf 102814874558611)) (lf 100617327796375) (lf 6107586579) (lf 132507192058031)) (node (node (lf 6644129827) (lf 138550948364346) (lf 6644129827) (lf 6644129827)) (lf 34638576148511) (lf 120960977551514) (lf 141304358756543)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 3557138469) (lf 128658296356966) (lf 3557138469) (lf 3557138469)) (lf 140200551866543) (lf 121510733455565)) (node (node (lf 1695889) (lf 3342661) (lf 1695889) (lf 1695889)) (lf 129204227498147) (lf 1646665) (lf 61029808136231)) (node (node (lf 10268893331) (lf 16912449541) (lf 10268893331) (lf 10268893331)) (lf 3691405331) (lf 15906480325) (lf 7584194605)) (node (node (lf 1286299) (lf 109961363914776) (lf 1286299) (lf 1286299)) (lf 101717107974313) (lf 14967054487) (lf 62129789829168))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (lf 56628540137507) (lf 2105505) (lf 69825364451407)) (node (node (lf 1712273) (lf 3342675) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 128106595147913) (lf 135805726941351)) (node (node (lf 3246879172297385738248) (lf 12482723847) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 31339638579221) (lf 16040730831) (lf 1135037413930401964)) (node (node (lf 3468267126628559306774) (lf 131952670539816) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 32438948806682) (lf 729161) (lf 679987))) (node (node (node (lf 110512261243017) (lf 3277083) (lf 110512261243017) (lf 110512261243017)) (lf 6715398561535624495238) (lf 4899512387) (lf 51683221241936)) (node (node (lf 801725406134829203) (lf 3187075) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228243495) (lf 58829979607107) (lf 131957033337000)) (node (node (lf 7969822186296669536392) (lf 17046683655) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680295) (lf 7583965257) (lf 69826438324271)) (node (node (lf 10625473221738958618640) (lf 119858981978166) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980074669) (lf 423388948615282714) (lf 141304224653533))) (node (node (node (lf 1417349) (lf 3326251) (lf 1417349) (lf 1417349)) (lf 6789194545579406164104) (lf 954875284611965060) (lf 15772475619)) (node (node (lf 117108525670547) (lf 12214255621) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914660876304) (lf 6241755211) (lf 129207851638955)) (node (node (lf 120407194820755) (lf 14630469649) (lf 120407194820755) (lf 120407194820755)) (lf 9076653869361651925158) (lf 51132995624981) (lf 131407411994831)) (node (node (lf 12013838499) (lf 126457259802696) (lf 12013838499) (lf 12013838499)) (lf 69823216672815) (lf 6241869901) (lf 140203773386943)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 131957099724906) (lf 99517413499043) (lf 99517413499043)) (lf 9371806279240076607646) (lf 139103053766813)) (node (node (lf 1433759) (lf 3260743) (lf 1433759) (lf 1433759)) (lf 129205167055019) (lf 44535120437257) (lf 56631426072614)) (node (node (lf 100615985488019) (lf 139271) (lf 100615985488019) (lf 100615985488019)) (lf 12282405043) (lf 5436465227) (lf 8389500973)) (node (node (lf 14832345237) (lf 128653061865496) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 16577519767) (lf 141303419363561))) (node (node (node (lf 188423) (lf 3293455) (lf 188423) (lf 188423)) (lf 88859811120685952419553286) (lf 5033730115) (lf 17114587355)) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (lf 1450157) (lf 128106595131529) (lf 9076870068535266394278)) (node (node (lf 84122774184073) (lf 14227767303) (lf 84122774184073) (lf 84122774184073)) (lf 30789882757140) (lf 14966972615) (lf 69826572574827)) (node (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (lf 12550824091) (lf 14564368585) (lf 1859763))) (node (node (node (lf 237585) (lf 3178789) (lf 237585) (lf 237585)) (lf 1384489) (lf 5167980613) (lf 51682952740896)) (node (node (lf 29139004465171) (lf 1089543) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 129206509478091) (lf 59930565173323)) (node (node (lf 50029725442067) (lf 11274616849) (lf 50029725442067) (lf 50029725442067)) (lf 279253966913945622) (lf 132505178595529) (lf 110621361578709332567638062)) (node (node (lf 1335331) (lf 138550679928886) (lf 1335331) (lf 1335331)) (lf 2072757) (lf 122610379350219) (lf 2089087))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (lf 8560118009301034123400) (lf 56630151012419) (lf 15772442787)) (node (node (lf 117110136316053) (lf 13422362629) (lf 117110136316053) (lf 117110136316053)) (lf 16174686383) (lf 7315529805) (lf 1062978719843958954)) (node (node (lf 981871590655615122) (lf 15704342545) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653868811560468630) (lf 414379549934632980) (lf 140203773452495)) (node (node (lf 15235080355) (lf 139651399532616) (lf 15235080355) (lf 15235080355)) (lf 12819325111) (lf 68725718605909) (lf 1153061708313116862)))) (node (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 810742502202318980) (lf 139654083887216) (lf 810742502202318980) (lf 810742502202318980)) (lf 2105535) (lf 1135028616763637916)) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (lf 1053944578930204834) (lf 396356904081195016) (lf 135805726957799)) (node (node (lf 6715326495144419672198) (lf 10200743943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550856883) (lf 6375989323) (lf 132507057873069)) (node (node (lf 4228128799) (lf 98967321215016) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 135254427353238) (lf 9445818464107210014928))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 5570617411) (lf 17114587343)) (node (node (lf 5570256915) (lf 3309933) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 7969930299079227113608) (lf 9076870067985174806694)) (node (node (lf 119307280507017) (lf 15435874311) (lf 119307280507017) (lf 119307280507017)) (lf 12416622771) (lf 1712209) (lf 62129856897103)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 119311240331416) (lf 17114783927))) (node (node (node (lf 368669) (lf 3162407) (lf 368669) (lf 368669)) (lf 252224121671548936) (lf 112713432342723) (lf 876643)) (node (node (lf 46731190542357) (lf 1089553) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 120410416439491) (lf 495455339820105802)) (node (node (lf 10404224882845128286226) (lf 12214255633) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107957911) (lf 6107603027) (lf 132507192090831)) (node (node (lf 6644080675) (lf 119859250413626) (lf 6644080675) (lf 6644080675)) (lf 16980025501) (lf 122060556427466) (lf 8523595838))) (node (node (node (lf 647185) (lf 3244351) (lf 647185) (lf 647185)) (lf 58827831894059) (lf 127007083520195) (lf 6644342821)) (node (node (lf 7822230220957683957892) (lf 14630469637) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174686377) (lf 14027432139) (lf 68727060930667)) (node (node (lf 1946378261) (lf 16912449553) (lf 1946378261) (lf 1946378261)) (lf 3825655849) (lf 121510599237781) (lf 8855513644349823500462)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 12819292335) (lf 6241820749) (lf 17249067261))))) (node (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 131956025983066) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 68725718556749)) (node (node (lf 9961593105864873607174) (lf 3195205) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 15503777987) (lf 7248314404)) (node (node (lf 10256632915856606773254) (lf 15704563818) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3557187603) (lf 14832771277) (lf 68726792478765)) (node (node (lf 414348759850500116) (lf 98966247473176) (lf 414348759850500116) (lf 414348759850500116)) (lf 3825541145) (lf 118761551593620) (lf 62129856946257))) (node (node (node (lf 565253) (lf 3260685) (lf 565253) (lf 565253)) (lf 56628003282983) (lf 2105529) (lf 6376087583)) (node (node (lf 1187977) (lf 3342673) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 128107132035271) (lf 131407143526599)) (node (node (lf 31338296188937) (lf 12080701492) (lf 31338296188937) (lf 31338296188937)) (lf 6863008549520194945170) (lf 14027448523) (lf 1135039063399416012)) (node (node (lf 4228112407) (lf 119858042454056) (lf 4228112407) (lf 4228112407)) (lf 34088820293674) (lf 5973385241) (lf 9445818463007429755056))) (node (node (node (lf 79790579942186610048679940) (lf 3162395) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005338427555) (lf 15235342531) (lf 6376103969)) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 1663051) (lf 131957033582792)) (node (node (lf 6789122479188201341064) (lf 16107233392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 5436448841) (lf 61030076833871)) (node (node (lf 2214846493) (lf 102266795671606) (lf 2214846493) (lf 2214846493)) (lf 12550840493) (lf 51133398278171) (lf 8389492828))) (node (node (node (lf 1417361) (lf 3195179) (lf 1417361) (lf 1417361)) (lf 128104984289447) (lf 918844288368394372) (lf 6913024035)) (node (node (lf 83418980840616371454885892) (lf 11275378728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 62125695672361) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 120407060603027) (lf 13422960712) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 12470404363979179180050) (lf 140203907735759)) (node (node (lf 3615787041520735256611) (lf 139650460008506) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823216705591) (lf 122060489179290) (lf 140204310388959)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 131956831289446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 139103053766869)) (node (node (lf 1302663) (lf 3162439) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 44535120453701) (lf 60480052543558)) (node (node (lf 100615985504407) (lf 16912523388) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 15906611405) (lf 68727060930637)) (node (node (lf 14832345243) (lf 116558433779736) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 16577667223) (lf 62129789599792))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (lf 56628540203047) (lf 1153025970560958624) (lf 69825364451359)) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 119311039013061) (lf 131407143297191)) (node (node (lf 3246879176145877778440) (lf 12483354682) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 29140480991253) (lf 13893198023) (lf 1135039063399170220)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 279255615845777434) (lf 5973286937) (lf 6577340466))) (node (node (node (lf 6198790635083801870468) (lf 3178785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486285992611741450374) (lf 46734412128323) (lf 423388948413939744)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 7969822190145161576584) (lf 17046757502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 101553901283135817486237712) (lf 69826438291535)) (node (node (lf 10805829785) (lf 126456051843126) (lf 10805829785) (lf 10805829785)) (lf 16980074653) (lf 423388948615217178) (lf 17249050845))) (node (node (node (lf 1679493) (lf 3178801) (lf 1679493) (lf 1679493)) (lf 8560118009301034123428) (lf 1630279) (lf 15504007363)) (node (node (lf 117110136283283) (lf 12214902838) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849709) (lf 7315497035) (lf 1071986469458690250)) (node (node (lf 120409073901723) (lf 14630920282) (lf 120409073901723) (lf 120409073901723)) (lf 9076653869361651925142) (lf 46734814781461) (lf 131407411994799)) (node (node (lf 15235063971) (lf 128656283091016) (lf 15235063971) (lf 15235063971)) (lf 69823216672799) (lf 8389369947) (lf 1153061708850118878)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 138554169589866) (lf 99517413531813) (lf 99517413531813)) (lf 1564857) (lf 139103053717709)) (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (lf 129205167022243) (lf 48933166948361) (lf 60480052314150)) (node (node (lf 10671546515) (lf 1187847) (lf 10671546515) (lf 10671546515)) (lf 12550840499) (lf 5436465223) (lf 110016824881924623630434348)) (node (node (lf 1810589) (lf 131951596797976) (lf 1810589) (lf 1810589)) (lf 12416622761) (lf 135254830153926) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (lf 88859811120685952352403462) (lf 5570601027) (lf 14967070879)) (node (node (lf 1812127763) (lf 3178861) (lf 1812127763) (lf 1812127763)) (lf 1417381) (lf 128107668971721) (lf 8781695141208057757862)) (node (node (lf 101715094462613) (lf 14228185172) (lf 101715094462613) (lf 101715094462613)) (lf 252230719546621972) (lf 16040714439) (lf 62129856929871)) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (lf 12550758555) (lf 14564368537) (lf 16510632114))) (node (node (node (lf 368657) (lf 3195173) (lf 368657) (lf 368657)) (lf 26940786663461) (lf 5704851525) (lf 50583441113120)) (node (node (lf 46731190509587) (lf 1106053) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 50031738724379) (lf 11275477032) (lf 50031738724379) (lf 50031738724379)) (lf 252231819058266134) (lf 132505178579145) (lf 110621361574202983892762670)) (node (node (lf 2617548835) (lf 139650191573046) (lf 2617548835) (lf 2617548835)) (lf 2072749) (lf 122610379350171) (lf 69826438225983))) (node (node (node (lf 918828892453732484) (lf 3277107) (lf 918828892453732484) (lf 918828892453732484)) (lf 8560118009301034107016) (lf 12027628456416746422278) (lf 1053968771877191842)) (node (node (lf 117110136348821) (lf 13422862408) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 6241755205) (lf 1071985919098699946)) (node (node (lf 981886983952629915) (lf 15704662122) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 396363501956268052) (lf 140203773452463)) (node (node (lf 12013887651) (lf 119860995244116) (lf 12013887651) (lf 12013887651)) (lf 12819325103) (lf 51133398294557) (lf 9445881518900173848766)))) (node (node (node (node (lf 1089541) (lf 3326217) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 17248542905) (lf 1135028616360984732)) (node (node (lf 139273) (lf 3293515) (lf 139273) (lf 139273)) (lf 1417261) (lf 396360752573235208) (lf 131407277777095)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 7449731147) (lf 139104127639757)) (node (node (lf 6375612447) (lf 100066832859176) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 135254830006422) (lf 9445818464107210014896))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 13356277955) (lf 17114587295)) (node (node (lf 3025491222364862709779) (lf 3342701) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719403) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 119309428007063) (lf 15436144742) (lf 119309428007063) (lf 119309428007063)) (lf 12148170917) (lf 5436465229) (lf 62129856897071)) (node (node (lf 14966579351) (lf 128654940913716) (lf 14966579351) (lf 14966579351)) (lf 1532085) (lf 1794139) (lf 2023655))) (node (node (node (lf 630813) (lf 3211559) (lf 630813) (lf 630813)) (lf 252227970163589128) (lf 117111478853827) (lf 811075)) (node (node (lf 46732801155093) (lf 1187973) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 129206509461699) (lf 495455339820105770)) (node (node (lf 10404368998033204142098) (lf 12215001142) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091751) (lf 5704933443) (lf 132507192090799)) (node (node (lf 2886000675) (lf 126456320278586) (lf 2886000675) (lf 2886000675)) (lf 1135009372759752860) (lf 999920078253801626) (lf 141304358953199))) (node (node (node (lf 385031) (lf 3277119) (lf 385031) (lf 385031)) (lf 58827831861283) (lf 13893181639) (lf 7315431461)) (node (node (lf 1237015) (lf 14630821978) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 13758980293) (lf 8389501035)) (node (node (lf 6241361947) (lf 16912621692) (lf 6241361947) (lf 6241361947)) (lf 3825655833) (lf 121510330671253) (lf 9372026984762365821102)) (node (node (lf 24741763391523) (lf 138552693194836) (lf 24741763391523) (lf 24741763391523)) (lf 12819292319) (lf 8389369941) (lf 17249067249))))))
set_option maxRecDepth 524288 in
private def p2388822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4040818a32971b0c0448b88db013a0d54097812d033a03445194693815a02ac05386c50f4a09c425f8731043e11bc3494b8b84e21cc45c4c21f0d212e1e39887330fe21fec4bd4a9f815a02ac3fd8a9e970b1bec5b14b83890612fa5c0c4570c6a25bc2ae85eb0ae52dfe36186b296fb18842f04b7b9042018a5bcc68f12e52dd6310862516e92dde2ff87c6945f28bc4114b758bba25ba5b9c2cb05012dc622584be9497201c5254b6f8dfe1f1a5b6cb6912bd2dae06f857496d310042174b6781be0cd25b2c6fd0f8d2d8e22b868096c31f6c3ee85250c562d7e0438753106a22d44634899919a22625aec44109fe11aa5adc1e906c20d1a570c801159a1c8c5704b59819204725abc39116ab090c13a4acd87b22b325a9c765048e1ad25a8c39106d92d3e3f787f3080a29fa594c48916512d36285846496971efc2438b490d66167c3b287630236026a5a4c01b090e1acc35c876504992d1e285846a8e4b2d14392872307b201da5a2c7d316870f5c52e4b418bce17742cf80c70c2a05ca252c59b094a167a52ec61514b92cfe3b385550f492cf620087f2967712043594b398b6e1672542c76515092cde35f86b4966b120c2ce4adf86f62b7a599c2dd04e92cc617b8276965f08e41394b2d84760dc2595c7310fb52ca63b186b2964f1cc43ec4b25843e1af257fc6ff12091aae2cf86ab0f6d2b5632c821f0d692b4633686b290ff021c1f88833118a21fa24dc21f0d2d000607f8001093623b41c287c3004a008c565833711e20bfc57583f507220dd4472821f15a9126e1c28ade8003000447680ff11d21f0c18a838b06e2126c1c388e504862afa24dc00111da03fc47487c315b2100448883e10b62008c01087dd093604c255dc51915fd00062d888e906fe008c01080010f7624440988ad1164a1f7432387ca800303fc2d888e902062aec593891100022b461ea890c8fef0e5c57640018042008c1bf8131023e2c7c47c8ab5038a236c469801f12022b444848aab11ea000402888e5072e0bf4360842f04ea100c3fb4001953a2b54112800095a32cac5948ad0964f2c9c4744abb91d216c407f802700462aec48687fd100224444848b2d0f7e240439d8ac306a21a4434b87d916561ea4237862111ea15dc2cc85b511f12cb61bf8023004204c424d87dd0fb20f9c39d873511e224044828ac5862e298a55dc5b101fe2b1448887bb0ffe242458f88f9165623d42da859b0c6a2aec47e4b2b804e00845604b29804e00842378483093a23d258fc02700462c7a562c8e9158a2c9e010802306fe16c409880ff09361f74592c3e7077e23c224dc0270046008431086490c8e15e447c859b0b3e16d4237849a906f021c40b88369647153432a4b218f5a15da58fc5ff0af12c76310865496371d3c3ec4b198e461e9a57ec72315f92c5e3de840115b12c5639d8b138cb61a3a588c65b0d292bae1fa8aea961f090c35a4b0d8c7a2c2e3ba87ee8937126c47a4b0989061aca583c7510fb52c1616d809a960711bc3474b018c52195457fc51b0fb12bf6392807695f70c241a94847919a211a57cc6210fb92bde011802102612bd63ee85250fb52bce31e809a95e3021c0af882f1093233c4244aef8fb20b441f84aed85fa10ba575c31d06dd2ba6331869095cf18cc27085e695cb18843ec4ae38ec21fc2570c6170fa52b7e012802315bb0c0419b4adb8c4a1f7256cc31507160dba56bcac911d12b56012802104b92b4e31b859e95a32a8447a47f791b6234c3fb863d0c7e026a3fbc8db11a6167c24486af013610143fb4acf89c6179a566c3d700ed2b2e1818ac9804a008c19b4ac7862a0e341b84ac58f7e2afa561c73b0fb52b062a684a0957f2ad44804abd8c6a167a55dc7fd121a2ae62f787ca956f11cc3474ab5804e0094559c65b0d092ac6190831f00392abe4658860955b1ff43e94aab89062a82000c8d9004e008400088d1010e20c4407889308f21272554c4830d712a9e4658892954b198c3d74aa38e8a1f6a550c5b50b392a7e3b087a4953b009c010849d0a2e128254dc30306652a6622b8684952f196c3414a958e1e1c440314a9387a201da548c55d0f5d29e62808a78951f04841aa42bf857e0a02546c899119a221253fc53714fd2a2e3bb853701352a2614b86f6950f197437d86de950b1d8c04d4a838eb21bda540c65d0dfe1b7253fc2df013529f6338801c850f05a40b8816f050e0074145829100ee134c04d428782d205bc26b84dd00ee0a1c04d4a7b8cba1b8a53cc5030fa529de207840d013529d63b387fb0fdd29ce37d868094e320b40434a6f8df61ccc3c54a6d8f76103c31f87f894d705c42f04a6988de14ea533c22906a529963dc8a638cda1eda530c8090011297e06c8574947f00241068a3e94bb184c03b4a5b879e1c7a52cc323064a007252bc6f10dee0aec281807694ab1dcc3b8809a94a720bc528c063149f202c4114a4d8e661a42525c8050011292633984e30de9291e37b8a458ce619d400e4a4381c229060048a3f80c620144668820947b20b446688a28e3f1c8438f80769477138451cc6390bb928963da87b3144928de1f387da946b120c2cb4a33845a08bc518c009010e2024467882e945f202c516c82f010d28ae22184410ddd28a61ca814e944f044c2ce4a2584861ae2511c0f50b0d28860b9800b00ed) (q (ReplayFast.packedGroup 6 0x2ff44bd8c050e3202b405587cf180d30261058684980f2c9c3d14c0592ee260c2f4891711b602743ec87dd0e620b443a5874512e61694328819d010e20b4403882118061afc4b3865d10c2115c54c8b630af20aac0c08062980702b405587a50f9a1e825fec98317c201a4032861b0baa2ff44af8621179a25dc3e189830c42022c0338c030cda1edc18e831f05322c9c37b4c0393061884600cbf712e52ffe0458067003619cc37b87b7063a0a625fec9830c422fe25fdc6f90d012fe65d187dc97ef1cec3ec4bf581be0cda5f9c65b17e308a43484bef8b4615343264bed84160cca5f5c7190f052fa605480a717cf044c1c9814e96d716ac5b54be38152029c1bb838517c52f9633686ee97c7254c089814e97c301a4032861e97bf0c043d74bdd802e006433b4bdb8452255a53ec91b11be19bc53e4bd984160cea5ebc46f09792f5632e8b8497a702b4055875b0e321e8a5e8c4570ae52f3e398868e979b1cd43ec4bcb8cba1bec3414bc98c421cc43f74bb592ee09a45da89530b6e25ac32e85b9178f2a644b34bc5839219525e1c7bb0f6d2f0612486bc977f092435c4bbd8aba2eee2f58574976f139c2f34bb592ee2ed437f897f07aa2eda55ec7bb15792ee63fd87d2976f033c1348bb6976b09a45da4bb792b60e1419d4bb592ee2ece32e8682976319dc3db4baf8e8a1a3a5d6c45715812eae1848354975315343c54ba78a9a1e425d2c0ab014e090c1364ba387ce2e861e28962973f1d143484b9d8bd216225cbc4550d012e4631085dc97130c443d74b838dfe2dda5b9c97707aa2dca5c0c2290d2909a64bb826916e725fc58ec6ff0f9129865bb896a9117157c2b08a4084d309a44ab820b172921b618c831b0039218632e870108b21a02371c91711b6027406980dd14811a4e30287c684d309a44b9869312ee216c4bd86e30cba1a0405680ab0df21bfc3d3880112fd216e32e8a728dc7197436086810df625ea349c26912e607f44bb80ab014e1b8c4bd869312be090c40bc39104d9204e1f083748d2719fc225897304aa19742d0891711b61efc349881706ee216c4b38b63089a15344b587910f1616dc409873912a6075c11981010012217c404c8cf1011216e05680a70d862e0a409c2a70b4219fc32e891711b602745b18455089a15344b5878b0b6e1cdc39a873912a6260c5cb810307c2021c41688071042018c0e58812902f03fc3df867f03fa245c46d80ab014e027413682770d4a1b0c2cf89670c4211542a686550c9a1e443c5819b03060a9c1628737101d1a4e33f897304aa07f432e891711b602ac053881710b609dc361896716c615344b587910b6e0a9c4a9837f06ae0c04349485b86ee0d5c1808b90902f19fc4b9825503fa168448b88db0156029c04e821f03ae09c413686c306ee259c5b184550a9a25ac3c8878b0b6e0a9c162895304662174403882110aa018c10780db039604aa405c80b08a62982409c7310f122c743fc480f94a6021a402c2a70f211b8e0fe826912e602ac05386c104e2090c4af89770dc6260c33f865d015a02ac402880f0e6220043d2480f8dbe1b743ec87db146e0a8c0ec82c9050210d427586290c4a21b426788171141201633f87c912fd1b8e05680ab00d2019c3b08a9f0e5a1e82349c1db06120c341078855100e20144328009086a1b745b986e084d325dc32e826912f61bec399825503fa168448b88db0156029c04e86810d221a3c3c5878d043e075c21984f1091e145c153826d0d260ddc4ad820f07360e3442a885710b6254c4af88071016204c5c788051036222c004804b08b6034c0964693922e236c05580a7013a1a44347878b043e10cc278848f0a2e09b41bb86931016202441188870012018c22d830701ae0cd2349c917112211da134c1fd12ee1974134869312b6081410687ff13061d1412a891711b602ac053809d0d221a3c10f82710d8a259c23884730fb21f6c16681ab010e20bc418880b101e2024433889b10c20024118830707ce1ebc140856509df1b8c36f84ef099d1a4e4bb83970cba02ac053826d043e1a443a287ff130509a634481fd12ee197405680ab014e023404586930df21bfc38187010f461e9c4bf87310f061b143e98269171209b25b6c0ab01520dec5b6426992ce095432e837704d21a4434781d708e22e0430785b712de254c5ce87af173e256c1c683cb12be0c244b14b9f85fe1eec180830312be258c20583750b1a1fca5cec91711b602743d6856500122014403882110aa018c1078b9b81b60cd25c0c9670f7611bc2d0896b1702167c09f85bc8d2707f44bb865d0156029c340869306ee09b410f869112ee02b4055806900ce1cc43a287a313061cb45c6895f17330dec5cac3d512b52e363de8b8788021fc2349c9770cba07f4225869312ce115c4b5844d0156029c5c3826d043e1a4439887450e921d1c4c185b70f76254c3f883e1172e10044af4b8792ee19740fe844b0d26259c22b896b089a02b4055806900ce2e3439887450e921d1c3d189830e5a2e1c2db87bb12a61fc41f08b95172f245c46d809d06a60d640ed830d020628c25c3c7470722257c5c383e1072e0e744ad895306022e3c1aa4b878e8a260c3dd8b86971b16843478691092211cc2db8953171a2e561c8895e97271f0c2cf4b8d971e2e345c8c39712b52e3e48b88db013a) (ReplayFast.packedGroup 6 0x2ac435587b70bce19b42734ab191be246c55846ab82261f0c64886ab07260dc2648c08900ca0c74190817286c72f843e788070f862de45318be10b7a120c2cf811914fa1e1404488df12360d8c647c7b70f86167c08c831d063e2d04271801c86c7022c04687b706ca0d8c35e87f30efd32363b58c5c99171f2c4bf4c89863a1eda643c21f16a1321637c87310de1294e46f891b090e29f4529801c99071cc43c54c6f92b6237c48d886d0f6d302e61f8c5c980311bc5894a63984a2de440389170152029c04e88db0bd2183c4b585a51802260c53185990b3611bc3df87c312e6257c39d868f0d2e1ea433287db17ee15d41f78629019e28cc0a480d312a5298e60089830bd2201c5bc860f12d6169453187c3022604642cb895308de31bc60589731903120c63fc9670a9a31c622b849898171cec34787a90aea1edc06f8c0a98df196453e8c7112e5298e600898312be298c3df897318a71cec5d187da986f0f843ed4a6392be30044c18b9912be03fc61a835505fe1f6c561873514c530d65d1895e9803201c5bc87bb18be166c07f8c010226257c615c7fd0fe6314461a4c0181fe11bc3dd808912360234034895317f2257c08e837f0032031c2f384e70ffa31743f987310ed60f844b983550f561a3a5fcc7bb189d2de603280690c3631bc2f4880712de2de45fc897b1802260c05580a711be246c03487bb18a6317c2cd8c7f12e628d424384670b0e033c0608a7d003a1edc17f81f3063e0c640f68c2b12b609b461b833698ff201c5bc85e912de31bc5fc897b1802260c62f846f0f76196c63ec68f0e6231ee3fe87ee981b29143db4c018c4a30043128c1d12ce28d63df8a3497f331bc5bc896f100e2fe461989830c4a1efc2cb8483181931e6105833698671fec3b08c3297f331bc4b78c7b18f21f0c3dd895f17f2260a63dc80118dd31e64b98c6f12de201c63c89830fde1cc432d8b79100e1a3c237859698f318943ec8c77815a02ac39887450f461c644bb4bf98c4a2fe25f5c0ad0156022c0468c0317d61e9a63ac0ad01561be437f87a10eb225da639c23d0d6931c639d868e98df0194034861c984f011412e4be3984e2f8c4af4c6d808a1272635c80112f531a639d8c6298cf153424c4c6586361eda631c6250fb131862378c5f8f76165a62ec7bb0fdd316e181833498b325dc37d8269176531461bb8b6d1729312e41880868db31b643d7466b8cd61eba5bcc96f00ca01a430d861d0b6e2de2619c7b90fdd2de66258c511306254c40385e916f225ec2d085b50f76259c2cf8c530a9a11bc3fe8657093e1fcc09183e1189e0fec619895e96f331444c188070ff61eec2cf87ef08de1cc43b08c2f16f1314631285b5181b259c05680ab0bd230743ec897b0e6220046064c4b9896260c31285e90b6a259c62c880118a131664c180ad015617a460e897b0fb21cc46064c578e8a1f6262ac3e70fb9312e4038c4b12c6163c62987fd0fe60f8462780ff1756257a629cc27189e257a628cc1d12f5313e3fe8b3c989b02ac05483e1085d312e40383fb187e31263dd87f2988f153432b4c45862e1eda621c01902e22eda61fc7ff187d31062f487c6987f1ff461f43bb89c629241dd85e6987f25fc4bd8c3d8bd2308261dc7090d0130e63dd859a986f082c4ab4c3587c20fec619cbab12c530c64bb875b0f4530be3b0875b12e6198c4bb4c2d8d7e196c4b94c2b8112246c09b80c1023930a63c086ee984f02a4053837706f60dfc4ad8953151f16dc07a8150900f201c5478c2592fe308e2f487ca98431c243e34c0b862a256a5fec3f512c5298e4bb8a6312e52a3e5fe808d0112183c3204807981625ec03280690c6a187431085e9015602a460e8967100e2da44af8c2112a616c41bf87fd085e0f541f0895b06021944547833498432ff42da80ad0152029c0a781510b2615fc25e4b69815602a43fe8b6894a70c7c3db480797fa17a43108c0b12f630744b387bb14a6201c1c88c21154204641ae87b714fa1b22610c4830d9129c639986630d1d294e605897b0bd22ff431080ad0152029c2da84c50986112c2bf846f0b26120c0a489730cb6254c2d8868f0d021e1c3264807981625ec2f48bfd0c4230744b385b50bd21884605897b17fa30744b3895f1842254c2d8864d0ca215142a581cb0392201c23784a30906161c0678973122e236c04e86c90cb60e5c34a895b045e0c0419c8087041a294a403c95f0f76245c46d80ad014e0274044891b154212f45ac844b0f6e196442d868112ee1c343c38a6500c625cc4108691100e08bc5384c218bd21884605897b17fa019403486350c3a30744b387bb015a029c046891b11be308455084bd021a112c22f801d09ca216c4bb86750f6e07dc3e886f49843120c60fc39d0d912a2633a8a88983b15342d6864c98370c041994c1987c21fc260bc46f179d304e0678c12982b044c59c4c138896161a608cbdd0f6d303e1058a96981701a431a80650c3a1fec05680ab181630363e887a2981718d44b7806500d218743fd8bd312ee02b405580a90e621fb43b0842f12e60ddc3e883c507aa198c3d3896312b60c0c605830306ee245c46d809d0d8a0e441ce896712be254c348868f0f5e11c42398565171e28cc1f2835498172fb44ab4c07889612f25fec06900ca2ff431a861a97fb2f844b586211306))) (q (ReplayFast.packedGroup 6 0x25ac6558b33140233042ce859f0b72188466782fd19a627f2667c42f078606d40e94cc1995625ac49b8cb713f2330417e8cc313f933062178ccf1981334e5728bcd0e622b444fd4cab885632aa666c59f0e622b92655ccb713f21b0c1e289ff199a27f42168cab0eb2334658e89fa999f1efc36184830b72013413a84c3048216742cb81110a56026a666ccb113fd332e11686670d212cce3dd87f10fe632fc31e804d14ee0bc45994cc78f0a200a65bc96b11f632dc66189fd05fa1b14662c3c507860f044ff80770aae1f2437c87a6998732c465d4cbf8f761fc43f985390c7e29dc1788cbf085d32de6618cb7140233144fe82fd198d33263128c56998f27f440089ff12d623ec1e1842d07821f2c58e8077195617a42f789fb0e6227dc57284db0bb928f62a78a3d010d331632d8c9f043e10ac13781fd0d061c2465d4cb78cb624dc4b587ff0ffa27f44ff87090d0607f4662826f043e32dc3484cc58f760b8c178878d0e6229b457987f899871b1466183c51005330e36289fd0ffa27fc38487fd0f9227fa660c1b1197f0f0c0e94cbd8c42165a65dc3c513fd32e631a87f8996f1eec39887f90c6a27dc65ac5ef184132ce2378b1494ab1f0c52a4cb18e121f22133c267085d32be2428596981b17bc3e34a5587220c741b6824313f224dc4b5823f15d6046c04d865b043e29545008c0d0d2132b626f8448981b24dc1c8831d06da2bac08c88fb048627e43a28c0d13f5295649b896b0c7a1fe43988a550d22198c4fd4cab92d623ec217880107860f044ff87c900ee1be4654c5570f41329e1de818d14ad32960438c0310311ca637c86f08e4f1c9c03a872899470ba40438c0310dd223e466888e99431a0c343865f08b5327e32d873b0d213276121836c99370c241f383a8993309241ba4c9780e601c439543738bc2177415d818d14f201da1b5c3730f660daa587c7c1161d325630287ca977f19c43e08bbe9923186430b8076991f109c20e836c99030d1c0c980fa98fb0ffc087836e98a714242ac4c518cb62d8a582c03f160931363b4840d0fe130fe015802f0b0d30d62d18c2f8aba2f42616c3030602271a53bc09b14ee3092615c413184b18fc3f94c0b837a167a602c65b0cba2832601c8cd10592fae22084e6973300ac0c98afc96f300ac017858896e30fec3fc4b618d7e31d2460c8cd1181298e3fe8c5094a7102c1ba4a35843e1a52436c8df123621b2449c76b0fdd20c66488ab1088a179a403c65b181103260648c248f0716d451a43bb8cc61d145f840c994c603244bd83bb0f7e1f0c3c143bb96f2298c4c180c9100e20c44af83bb0b3e03fc61a889317321a2448b809d011a01a43ed835906aa1cc4167821f06122d8435e89630d9e310c53e4893819225ec5318783930630d44008973130631dc3ed46a786020dec1aa43bb94c603244bd86a716f2260c403808b011a224c39887830e320eec4008bea877725cc237891b011a1a3c32c8c2d146e1edc24583bb12c5224e4b9846f14a61f344494a53815a02ac522c8010f451a9e5bc88070116019c46f891b011a01a424386a70f6e296463785e709ce1c643ac86f103ee0a62418c0c912f6201c418859f0b3629142438ab10f6e1a9e34c86a7180529165bc88071236023452285b90916111c64b4a45819225ec4b9846f16f2183c2de847b09522ac460187b70e621964347483194c603244bd8119106211bc529880112e6260c449cc77162520c6089811916f2183c064897b100e165c2de883114fa1afc35c83650f6d20c608c8973148a044c5bc860f100e165c2de896b0b4a03244bd85e9112620c2522cb7914c6260c403808911be246c3a28a4512ed224e05680a70f5230b45b8857290632de453189830c1e25ac0898973100e165c2de848d019225ec48b809d0d1e1a446058c050c5618a43ed82cd010e09a44188685119610cc449847698172de440381190112237c48d8a45948a323a531c0c912f6201c53187fb186631744b98c2f18ba1cc43dd87f30802257c3478c2b08de2f8607f859e94c725fc064897b0bd2298c3ad8b6f12ed2d0600c80c7176d298e4038c0a86c71d8409fc7ff18b903265bc80c90c1e30f44bf40c997c20d8c4af80c90f7e1eec4b98c53130503265318c59027e2f841b180c9011602245a083c508292d0633689730cb2201c5a0859f08de31f25a0c95f100e03fc615413f97c20d8c4af80c9168230fc09f8982987f2e8c3ed46ed8dda0ef25d1c73b0e6a25cc336897696832d045d1898296830f8440386ab8ffa1fca064c6ab0f6e201c5bc836317c2298c1e280c8827f201c61f87f28193257c2cf80ff0192246c0448b59027e31345a084e318b1313617f88df1236296400e89630632256c1bd835507ce313463fc7fd13051aae4b58a630b4211bc64086aa98df02240328c4f819605ca355c46f17c225ac53185a1100e17a4355847b18fd1aae4b9846f1236023424585b912a61aac3d48b6b18dd1aae34787310e76260c3fe8c5c86c72de45f08a63100e1f0c1b186ab192a313c3e18c97888a179c64887b6992b201c531896b17c20d8c35587c30b3e044c4a987b705fe0c544ad8c93870a2d9a627cab10f6d1aae3e188df12361aac2cf8119148a3162355c65912e61f0c237868f0e76313c4c143638f862de4403808d00d20d8c089859f090e) (q (ReplayFast.packedGroup 6 0x7201dc03b003900c6018801c9107234c00e40938126007201ec03d0039018e44180628013220c004481f9106207a043c8b5010d226e45a889e904f23144134815918a2052408c8c5102122564628894901b232c406485991962162421c8cb108520ee465883a903b232c40e4877919e22e2433c8cf11352196467886690af233c42b4839919e20e2419c8cd106521764668864907f233442e4835919a20fa2b3c8ab0acd20ce4548566905722b42b3431390ee0c4a043c835010d209e419808680c720ac0314825904a018a40ac82700c5002640a800890232044004480d901a0022675c65d15212d2e00a8b4a969300545a44a33806e28ca608c0cb18212d3e0208b4e8e4b20043924b5b863e2d6a571c7b915c5326618f8c98950b1f045424c9d8f82327263ec39318f92d4e3388b5296db0ddc5b64a8b80822a2a082c03502090bae05182ea950719b454142ed81460bb20e6c0a10399039601180e481cf008c07342e981460ba2107c025041d041e01a8106846700dc1194231806e08c211ac037046908de01b823688ef00e423b4479807211e222dc02708b501260108048808f0084023454f814a153a025c0210095038e01180e2999f0abc6674c53815a314a5e9c7fb17a52d360178b4c968f00bc5a34b59807a2d62555c7bf1555122e020848a88d300bc23440538076014a2acc0ad0ab1156e056855a81f300ac07c40fb805603ea07ec02b01f9013e01d804e80a300ec02842bf85420afa0e9c0a903a529fe0208a7e823b00f408e424d807e0932232c02f08c90876016821c84a300fc1284253807e094a127c03f049d11ae017846a88cf00bc233446d805e11b210dc02d04350866016821899a700ac6694beb89fe2faa5aec02f16b92a1618e8c9c850f2a1414387bf13f1291e026814e850f291c1434ce18e6a1f6a594c4e10bb92a16143893712d60fdc1fc809b11f62ca46708ceb05fa2a1436087a50aaa14a429586bb0d6608f4337801d0b3e165c08685bc9a07122435e4d018a7214ac3d24cff8f3e14b43d34b29850e0fec50083e10fb60a1c675880113fe3384360896b126e0fe41fb809b16520a1c1fd8a0107ea272c4b488f9126a19b44fd874d19f62082675c9fd050e0fec50083e119d61f6a67bc4e10cda1db43774ceb99c20a1c1fd8a010e6a27ec336893712d60fdc1fc809b0e6a27ec39883e10fba18944fb8ae709c20ee437b4ce1850e27e4523c3fb140224dc4b583f707f2026c1f088fb0fb61f7439887450c4a27ec4fb84e115ce0ee40b88a46994718ac6514cbf8906167a65dc1b70b3d300e1f687da966701340a84b09843e11bc35c4a558f7e2ca2417c7bf161120b63df87b690471ee43f84821992a1d2c043882f119e208c3e487070e0a018a143ccbb166627a4143839d131e0e5c4dc8a5513960ddc410882c95e703440954a958e361c7403b4a77854e0cca52cc1850f95192e244853a850f20b43258a5513962ccc4f4896911f224d44b588fb0b5a0a1c4fe82fd085e0efc1e283c3078207144dc89ff00ee0c041bd8d0106661f2427482ab19f632543ed8b0119ed28be6018086850f29544e58b3313d216b4416864b12d223e449a854d077e26e4180837b050e1e2c3c782e319b210bc1e281c513fe19543148a2e850f29544e58b3313d216b42a6882d0c9625a447c89350e621d0c39d87410e6a27e44fd866d050e0b8c3c88cbb145f33ec64a8a2e850f10bc0e28286905b2ccc4f48a01105a0e741cb89b914aa272c1bb864b19c224dc4b5825514b227f43dd87f3189a18f453b4a598602263c4b488f90a9a1e2c3c782a919b20ba443888cf104632ec5cd8a94905b192c49b896b105a27f417e842f197e1eec0e787f3189a2bca416c3c519d520863e48c9519f625a447c8935105a1f6c3ec83ed0c522082416c3010b5a33ec680882d0a36148c24f8125066920b61808cfd192a25a447c89351043021c41788cf104633fa325ca55139629644fe87ff140220044ff8cfb12d223e449a864b0fb61f641f68629010e20bc4678823077e26e4180837b192a1f243e5860300c60aac199464b94aa272c52c89fd0ffe280440089ff166627a42d68cfb12d223e449a83bf13720c041bd8cfd192a34043e487cb066a0ccc301864b0556018c4108827119a23144168853010e07342918125093d34062d68c9506020dec67e8cfb12d223e449a8b01010e20bc46788230f9233fe389871500c533f616882cf06a533ee1f78cf98c561f72517ca2f152933de1f6880e99eb0c041bd8cf38f96331e0c2833494b3331c65d4287926e25ac47d86550cae188431285e913ee17742f084e3050e2964653482980c622d44144cf18f521a02663ccf10f8a331a678c7fd19d733ac4ff4cef8dfa1f22675cb3313d215343dd8ceb0ff21cc4676c7090f1533ae3108635183a33a62f789f699cf1e7c28487a4998b06d42174cc38c4a2f325f0cbe106ad2cce5998cc313fa0bf43628cc499cb10f43474cc592d623ec6624ce390362026404800899c31cc466fc7bb0fe133762f78b64949f0ba40318a4f10e1336e32d868f0f5e10f423b48899196222266cc2c305820d4a599c4271665335e0678334910f233c4434cd58df627ea669c0c3031603f2667c1eb0435330623786b2996f1dac3fc4cab8e621fe2599c937196e27e424186c30f7e) (ReplayFast.packedGroup 6 0x386e18f832108f6252a70cc7af0cba198432d82370ea60b9c12d4e1788ae15cc3d48a989c2b0b14167825a9c270b2c4074e0b8b4a382a21cc4390f5d383654d892111ca255410682051c023832708c5750af2376422c8b7a9c1f28bc5168b7b1bd211642bc4e0d8b4a37fc3ec87db0c5618a41f48e0b945e312c5168b7b1bd2113c4068a5f8ac2297a227c55f089e15ca6bcc35519fa35e40824dbd8f8636f2704c84f10a228bc6f48e0795761932702c0d90aed0b963c6878b05ca354a701c675051a1bc2700c8e712ae1c944d68735168626aa6ffc30301c20cd26bdc2351af637da6fec015002200fa6fdc04504bd37e6092825e9bef35fc4d74df58a8e37ce02284a09b17121c35e4d7b9b86362c6bd4df18e16152c3c54dd18416196c60787511ba135ee6bd89a49b17362c1c1893b1b1537be10586869acb0f645668a790a1a17946b285889b17183c5bc895706e618846c187251b1626aa578c2cb15e10dce1b987d29af723ec4b5820b0e4a27f45e589fb16872d0c6bd4dc58a622faa6b2c0c31a5d08d611a8dc5138a26e4474892512b226ec2d285eb0aba18942e687dd02b20fa41d18d649bdb1d643594deb8e6a28da6e2cdc3046a37126f4c6010bfa29426f3c3831b530c0c6d44de5866e378e3d4856f0d0937166bf8dc49bc317b45284ddf8e7628da6eec59d0b36121c2428641012a093a6edc5eb0aba2daa6ecc55f0ac2292a6ebc5fd1b5d37562a685af0c99371618189a5134e18943ee83e907d616942ae892111ca25546b242359b8a08d4475895b138626ec6ea8d83137d3756312895b11d62f3457089c09ba7159440642359afe08d26e8c685145a13e45284dcf8e2e018c45f4dcd886611e211ac235135e255c4738d83135508d66e28d7f134e189449088e512aa33246e7834918c637343a68aaf046a197418187af0cd21594406820504fe079a6e7cc55133d37363128c630e9a1d2c62583eb0fb9289e3e18a269b9725c449e880e9b930bac1304dc78416304a6e2cdc31389304e3428c13066d370e18189b1041637061c183329b7f16dc6dec1130b3536ee3e185968cd319a46dcc5630f5d36de0e686569b6b089c1118a309b6716dc2c04db18bda36be2a3864c9b5b1e0c555882f0a7206fc3204dab82260dba6d4c2070665369e130825f03ae08da6d2c5650ac605645184da3942a15344f74da18a7a19326cfcb6b1ad136761f38a669b370f9c1aa4d9993de23dc4b38d829b2f14a42ac4d9587d60fa44074d938cba1eba6c8c2c110e20baa6c7c6f9181d36360ad8a409b172f344d64d899226260c6c18a189b0f153424f4d85814a028432a4d839af6185c5664d818cb619744ef876b13c125be4b780150022004c4554d7f84160e0c54d4d7d86061eba6b3cd6702b935ee3e983d90e3d35e64218c4a9aef0c7c1274d7594f21124286850b0fa535ce0e6881510a535c62fe8d6f88b215ca6b6c4d1101a22726b5c65b0f5d35a62ae85eb0c9a194455d882710a607340bd85cc9acf21245164d658bd61ebc2ba85cd0b96197c330864d016614545184d638ca22c042fe880e9ac335841be8383136535864ce837b133d357e14486f29abb161c21f859c9ab718f431f80149ab314ac29a84c29aaf34e4223859c9aab0a5c6534d538a96151440744af895e12cc3d04d519aa2267c1c389889aa30dfc1be89849a9f1bfc4e84d4d8b5a268a6a5c387008a09826a4c5ef1415351e04680890c81351612386bc9a870a5c54a86f09a832a543774d3f813214c469ec6f705660a6269dc5350a62112269cc041007a16725cfc663173d34de2f78a049a5b34b469ac6ff143134ce62a89d3179a2742698c7330db934be0dd81729a5b349450c4d2b980a34a637f86809a4f233c692c65d0d01348e38486ff142934862a68045093d347e4d88a1313ae2e0632d8b809a3b00b401583469a3719d468cc3190f6d345e3ca87970ddd345633987b69a2716b42d8898c9a23117c25e4d0f8cde1aca029c0a700a534362c2858101ee2fac685c1730bc93426005800d064d341e00d81f709ca1bda682c587032a1602667c11906dd32662f788aa96971104230893e925f005c18d892e96931ad435e84a90d99253e015802f0b05252e193803d007e0daa4a3c07302e5250e020803f0d7924fe37782b30e5d24ee1058a9a926f239c4ab85871266112c32c86809267161c2c2850b0baa18441598076925f03bc495c347056e0862159c6ef05661bda493c209152d247e3378b4a923719bc5a4401d9216007248cc8fb123d243e477891a91ff243c48c48d39226234a467c907119d233647b88cc919723ac46548c591c6231245cc903117122d647388b4915b23cc45648ab91fe22aa491c7c11931026e46f809a9153237c454489f91ba227a01dc029007500c646a80309107007c44148d7805a333a029c02900a5013e014804e80a300a40284049813e0122023c09f008d012e04f804a809300cc02440478066011a025c0330095026e46b809a802b005404d40138026026a008c011013500764a3801c923f24dc00e491b9256007248cc94b0039234e4a7801c919f250c00e48cd92660072465c9270039231648f801c917324fc00e48b592460072456c92f003922ae49d801c9153246c00e489f92320072048c0910039023e047801c8083010400e403f807e)))) (q (q (ReplayFast.packedGroup 6 0xcc4a489311002361c4a242598706082c12c43ab875635261c18dfe8757379c2d283ab004e008c2bc43ab87d218a431583ab072624744188a2f1aa6213c6db43ab8f861f5c1f08621073e0eac01c88d5006e2474089836f0b3e0c7c190894b090e1a5c49e43ab87d20f84314862b0c4239a45178a51109e073432b8d530a8e0eac418c9991002265a1d5c7c302260dbc2cd859f0b7220c44f988f70e4a27c20c3c1871a920eac55c89ba9cd71f2415283a69cd30fac1f48a2c9ccf2aec291849e9cbf1c544934d9b8612366a72ec3fd1c190eae6a48187073e27146b289b912b224944748e5d075631543ee8c9513660fac1f487cb0bd2180c73189c50fb21cc43e2851316361d2c4de89bf0cda1f2437c86f105620f7c0c9818d0bc219b43e0895b11d618dc706824b0d7a162c49943ab933a16fc4ac892511d2188431586290f96180c3028e650fb6397c516884914a21f2415283a707560c440af4e5f870e397a732c959124a23a41f48e63945a2944730c7150f91397e1628751059e26f412f8783008a26da72ec9871aca26e447587cb0bd2396462a87dd13660f8472dc3931c8d39664ce86210b6e36fc4d98d6106120f9c1aa8afb01fe08a42cd87bf1379395e27e85589c1b256c00880150026232a6fcc5a50bfe28b451780871c62294443788c70006001c387870509ea13e417587530cae15e46da8df89a93061c7068e571a921f2a72bce0d030e39241c18da89bbb1f0c089836b06de0c7c1908ddd129533a62ff8ce89b5338340c38da91c932ae44d34da99c1a061c6d48ab911fa25b47244da9957236a272ac3931ca7044c3e1836e9b5325b449c88fd1b51392e4fc873b13f9383670689b10706392a728c1a1016e057a725ce0d127626c270dc1a7033a04ba706ce0d030e386c6bf89a51c9639343ee4e4f802622d2726cd61070a35344c24e4b8fba18a43158c95124223944aa8e138f961f24301830315360e9c3ed82ab1c252b7e56f88ec9c930c0c3e58c9507521f74301862b1c85386e70681871afe386a6d7c6031b5d386e4d285bf15e60ddc1c283e707d20fac1f089a5133e26146a687c91c361f62723c5b71c91386e37c899f130a248447388e512ae255439888211c8e26aa6a6c6211b7d2bce1f3899f124223944aa83e907d60f841818d4d0b621f2c64a87c915360cd430182ab01a22bcc40a8b7b0fb2213442e882102be0eb410282829a9b248447388e512aa0e7c4c283931c9635343e181131672386c1b74e4b8f9632543e48a9b0c060aac6bdca511af628b2724c7c302260dbc59c836b063e0c842c0843f007d391e6df87c3022618dc319836f06d61ed418f86f105aa37f26bdc629089e2aec3018d730ca91b5e36b828295ef008c010800102592bce1f483e707d60c0c3148647104e28b457b884d108a294415283ad02be35ec5794dbf8f8636fa722c113029936a63e58603192a0fa41f58303153636a4721820114a220a41d68a2d10d618a414188210fb138f61f483eb1b52294451686291c79390e1818da9066a2054059884d02bd39066d48a509c7f000c00385669c7b21445168abb039a195271dc3031bfe0cd406c815e9c1b35940c34e078e2629026b2c5ff0f95113e3148e06846b28bc2278a2c830f0e7c11a8187138a23ac4ad89c31c1a26e430787d31aca0dca71ccd530c9938de32e89be9c5f270439d89bc9c5726fc39a89c081af16945178a2d1bd238042ba857308b2114c5bd80d71011383671b8e0d1385386622b849c9c1b1f6c4ad88eb1c1a1d345a189be9c1b1f743158e2e90171f7431586210fb6149439885a512b224944748e15145a021c40588c71c1a26dc5d589871c320c241a98229043e38a44de4e199c2a18ac29285a51c5615d43008e18975716e42cd80ff02262eac4d9480b9bc628b4405831101660ea271bc9c307d60fa47174e35840638ce1048e318b4a28bc5168de91c6238042ba4e3181ba034c227cb7b089e2022717c95b11d6256449285bf168a1c945a186f9138226fc32e873510b6218436e8bcd08a614742678867145938b635f882e9c3328b40438e0f1016218c46383111c31336e1f483e707d616944ac892511d2188431487d7145a20dc44b8e2b0aea15dc405864708ae0c4409589b719b603fc65f89bc9c57312c4218a2d10921ea43d685610d06041c09581cb1c1e057c15283ac9c53120c35e480b9c4e1ebc342830f1015389e330865f101138963308236830f061c6fb4e239bd22dac700c55f0ac220226bdc0b7020d358e1c0893a8c9307c414c41879af608d40c38dc2874b0c7c19088d2830f358c7118d61030e0e943ee456f8f82044c59a43a5870a26142d286210f86044c2cf859b08de16e44d18457093219142b985790f520cc454c418787d20fac4ab88e7124223944aa830307b238043928b45135a1be438f89ab0cba1ebc42d8683150e1e2c3ec856b0ade08341d28649030e354a711c3831ac538863e18e170492167c3198dfc966b16e459a4e17849212246fe4e0d88ae2a6470b86870cba196c6f4870d0ea5382622b85769ac724ec7064ac98b4a38240e68d6284b30c0c2d2833701be03646d48dff15921f6c3ee862b0c5238547058a2f145a2064427886f16f621246f481cd02be195c1d785470a96077c02482eb04b1387e019803704b9387604f80a304c1) (q (ReplayFast.packedGroup 6 0x27ac6df8783139a367450143ab8c1e335c2c242cb8c5218ac310817b0606061c165894912fa26bc401899907061e146df89d507ce28dc67e8d7906aa0d4c04380b9016e08a446387af075e1b6c3a942cb906217a43128303030e0b2c4d389910b6e0e0c21242cb8bd20c0c1d58383059625442db84259cde16121d5c6210bc2054c57842cb8c420c0c1c18ac90706331c5658de70c4217a42f081530c8a18a43158569060610943ed83af059628b4625883910ca294455384f710020eac39a828300060804072833687570eac4278afb1af21264114800508f11096310842507ce20041d54cc78606331a418c6290c56189431083031ce220c449c89a7132236fc1c18db7139920c63108303106226bc4cc83831b7e16dc4ea83e715f60d5411480ff14221efc2cd48319ce2188430785e10bba054c310883115e326146df8c9b133d20c63108303070620c4564c035006e24741ab8dbf125120c61c18de7060620c41d4484f875627c457d87830452283a418c62907d239a44328b7906062a6c19a83ad0402033c14185890d9e13fc5f5808d15990eae4188dbf13a50966181833507520e9c06c81a515e105ee0c3817b04b21f741f583e90756255449089a7134a15742f585a51b3d0eae3ee83e907d61f641d583811cfa27fc47c8969126a27dc2d888011bce27f43a08e811cd229446a985ed0c990eae3ee87d9075627fc47c8969126a27dc40089fd0e8239a46f3884f0be23782427cc5513961f6439d89f9131e30742b789e887571f7473b85eb0c0217f447e893912da0e0c2d28e3c84b31894315862911fa24e44b689a7141227dc2d28e7d1bce352412c83e91cd2209c6f48853100207345038d530cad05ee0c385bf02f60eac3ee87d907d60fa442789af12aa239449089a5100226b43a08a2d109237a466983851591334e3ec873b135231544cf87dd11ce255c1f0839f130a0e4c73a4ac986062a6c71d82a30759213e3ee83e907d61f6442783811cfa27fc47c8969126a379c40089fd0e823a045168a5109f613dc6f7484f8fba0f843ec8c55073e213c4ff896b11f6263c4e58801072627f439d8e7513f1213e30087dd07d20fac1f087d918aa0e7c1c185a51bce2b2c6c28ac911aa245c4a48929123a20041c989451cea1cec49e43ab8bd20c0c31083ab134a17840a9884f19262612427c3a907ce39e44cf43ab8c8a18a431586210bd20c0c1d583811cfa27fc47c8969126a379c2f081531d0220044fe84250fb60ebc39a8743145a2194528828309ee08040f28684884b1f5c734878b09f629421d5c6290c5618842f48303073e0eac4ff896b11f625a449a898f0706379c2ee85e102a6334c40089fd084a272c1f38a3715f633f41d78735044228b44328282884b1f0c089859b0b3e16e4222852f00a6109424543ab8c86191431085bf06060eac427809f12ba25441c183e706aa2bec07f822912e21efc59a8e390b3d213e31483030706379c5658de9109e0f9c4948e688757190c32286210756027c4a887c30226166c2cf85b91c7311bc2d3c49f12c910960898393028e109473a43ab8c8618a431085e90b7e0e0c6f38acb1bd20eac12c8039123a1f0c089859b0b7239b21d5c3e11cd2235448e83930f86044c2ee836f0b3e0c7c1908445008105ee0c3817b0b4e31544cf89cb12ba16941d58e728b4f0c0c31586290b4e25544728921134a267c2d28d6107ce28dc52f8d7915f633f406f8b6b145a0cdc0eb8e008b4f18a431585bf0606169c1c08e7d13fe25a449a89cb1bce0f9c51b8e8106aa2bec67e88010202088451689fd1092219439a815f05060eba2d3c6290c560c0c2d38969126a272c1c18db787ce28dc6bc8355016231e22d3c5a7014a02842d286568b4f16fc18185a51a92169c427c259006a00dc1ad89288b4f0e0c56586290c560f9c1f489d5125220045178e3d13a6213c2a58db682f70c0c0c3817b1cfe3a0c1d5c7dd07d20fac1c083ab13fe23e44b489350b62379c40089fd1d0238e21d5c7dd07d20fac2d38e71089e0eaa73fc3031cfe3a0e64989a49cff18a431585bf06060e0473e89ff12d224d46f3880113fa3a0473f87db0e8628b44248c79060603440af83a89cff24d44b486290c560fa43eb8a2f1cfd3a061818b9a9cff25a447c8df116f539f606f8381060631e21d5c0df0b4e0e041818de715960cdc1008e31006a00cc096417b830e0eac4d7895512ae239c49089a50b4a39f43ee87d907d60fa43988801135a2f343a0873b135628bc4d4884f0cda05ea73ec98512422554310862b0c521f0c089859b0b3e16e423789a31cf21f6c73d8801135939ee2d2854d0e8628bc40c8047093d39e631087c30226167c23788e712ae0e7c1f087d7072639d41b5849b13510eae0c383ab0fb239dc4ff898f100227f460e873b13d215bc4fc4e778b4a36147394e758f82044c1b7836b12460c84125894b1c42121c569417b860619440e6817902f61c7c1d682790de139ce3ee83e907d60e0c6f38d4915962b24328864d129207344008851128a152c52843ab8606061c31083ab13fe263c1c187c30226166c2d085b900a627a41c9880113fa153432b81c5028e39be0678c788757061c2d283ab1ce239ba1d5c5a5075639c605280a10cad39be2df8e6f123a0962737c6210b7e1f0c089859b0b3e16e42378e6d84b2) (ReplayFast.packedGroup 6 0x2494474839f1002270442786210c4a18ac31489bb1756261c24d87db1c261cec6b089bd0f8637860898de10912167a709c80113821cd44df8731130e2564492839f158626f43368e1309c237844d98e2586120d546bc80b7075137864ad88eb072639d41ff8e5c893718844ad88eb073e0f841f387d713660e4c3e181131cea167c1b589bd08de126a5d5c54d091a26e42d2811f008a16f424f846f0b2e1efc3e18de0909f15342d28dd717de1f743ec86011c821d046ca82e71a960aac3c8480b9b86270c16589b90b4a26744e28187136e202c1bb8d61070e20044c389c11ad2261c4ac892512b623ac1cf87dd0fb20f841f583e9109d202e6e189b713860b2c4dc85a5133a27140c3880b130e20c41f389b3100227045d58d698c42336e2dc8dbc9757261c1f389b307260fa41f583e112b224944ad88eb073e1f64427cd690e7626ec73a89bc90631f7431085b9175636f43df89b3106226f2405cdc313860b2c4dc89c5030e270c4ce88011382213c4058a371be21f6c66d82e70e1a1e3266dc9b30f8618a44ac89251cd20fa4312862b11d238c4528820301ba336a405c6250c5218ac4ac892511d21f5c3a187350e7626fc4de866d0f7e38d44054df38cce088c348484f933a16944ac892511d231543ee87d907d60fa439d8741145a312c557884f1c6237a410186610c9a1e1c341484f85ce1c34104825b1c4a1a0a165cdc3133a0b2c2d6848d138a061c1cf880113821b342a6884f130e39647448c1c909f15344e2811f008a37cc24f844b08de213c31086251d0d213e62a87d9179a26cc398873b137e213c4de4e8b8b023526220893789fe119a165cdc3030e26dc40089c1138a0e7c1658987126e188431289bb0f0635246f0c9bd1bbe26ca49bc987138a256c475839f18aa1f743ec89b307c21cec1c9893713790b2e6e18187133a26dc40089c10ad2256449288e9138a047c2d882cb1d16188431289bb0c1e3782745c44f0fba1f6432686511cd2152c3c381cb110e3a2c52842cb9b8626dc4e285e90596188431289bb1bc317842da83ab1c990b2e6e18187133a20044e08569138a2564492895b11d223ac1cf8c550fba1f645e689b307d60fa4398873b0e8226fc51689bd110e0b2c6f089bb0be217b4528870d1d1708246504e599b86261c49289c51cb23902744c6210c4a26ec6a4860f0bc226cc0a98c9a9d0f26ec3078e858bc23a0e1d585889cb3370c72c89c49c831f743ec865507d60fa43a081831c8139fe2ae85ca9cfb20744124e798a9613e43c54dc382f6370a73bc335019e1622739c5e91cdf16d42c04e6d8cb6284a726c60f0b091b5e0d380be83cb079436b4e49819e05326a9c0a51aa539066c28d9f0ca938f63e58c950f92180c38a8b7a9c7738043d74e138dde1f342ee438187023a047204ddd8a52156a579cddd0bb905ee0bd8af30706384c6b289a49c272bcc0bd83831c9a0e146b083770f961f741f0898511ce17a47234af382f624ec7248d65134a248447289550b7e2bcc3ee8af50c5632547094e398a8a13426fbc3210f6d30563e18c14926717c44994d498c1e16dc2c280eb01e616045bc8dbf0c661f0c089859d087e35240204de18c1e177426d8acc9b9b0c7c6dbc6750f6d2d2613c83a6926f39d46db493382ae1732276c5cd09da174a165c7c10cda200416587b706420c7c6e6894285971f04336860f0f6e0c8418f894309c61bdc15985e505320eac1258b49126505ee6fb82cb0fb21f741f08c5502f6061c1cf8d7f133e20044d6873b135224dc4c2839311ce36dc47389571ce937760dd85e4926f061c40089ad179a26ac3ec873b135231544cf8731073e047c49b8bcd13561f6439d89a90cda31544cf87c10e621edc190831f116a121c2cf83650d7924de33687c1100224dc3db8321063e22d46e6cd3f090e190435981bf15421b3249bc66d0f82183c3db8321063e22d427186ef0bca1bdc15986f907560a6449b824b169136de2db8ddc9b3f073441388529a9334bc18f85e50f6e19d45f54cd38caa13cc3284cc7808a399a578c24b0d792b4601980371597082c12e48af848a0db2427c7c115a10eae0c580c301f10b962da859a859737dc16583850c4a18840bd8303030e0b944d3860f075617842da815313460ea449089550c5218ac1f487d7010e21d440089ad0db715343c5878f05520ba2172c2cb070a16c47408acb0c5218ac312862102f6061c6f382e50fb61b6c49c896d1002281c39d87431aa6280c6258783154e27ac41ac045093e373425046db8c420c0c30785e102a60ea2172cde7070a3a0456586290c5618942b4818707ce1f5c36d82e5127239a44008a511be2281a172c3851d022b2c18182e507551b6e2d883850142016404f8e71026204bc30580d1115e20d408342e58fae0fa41f385b10c5218ac2da884f159239a46a982e50db6294427c8df313912b2601c80331b0e24c236dc6210c1e17845bc86291cd2294427486db12ce2b32427c6210c1e17841f483e70c52213c0228ac90db629444388e6905d600dc12f4ac99002274a427c80113e11b6e3e185b1023e01142a3849f094211bc225859f0b1204640c580f8859718840bd82cb0b5a1b6c4d7899913e60e0c6df878313aa28441f3883184522bea36dc5ad0b42189418186db134e39341d546db8706188418183ab1322))) (q (q (ReplayFast.packedGroup 6 0xcdc78182050c0e38422b5c2ff0ad61ebc78287c90c12181c330865f06ee0bfc46e88d5003e1c5433d867916f60ccc2bb8a4b11d6034c1cc88e29e0b33143e3456b8f961ea446e88d5003e181c304856b0d021a1438a820311153c0e1bb88dd11aa003c006801f00160e5c1ce88cb118a398406f8b7b066e08146ec87af1e0319f42bb4efd8ae20cda77ac33d001e0034005818707aa1f4c46586f90e323b5448383911d3e22d2778c02f005616842c385a511f5381e3ac8e2c998b1ebc33c8572990b0cdc33f85788f27072c32b433d801e00340058187184623fc007800d00161f541bb83c5067a3b5447988cb072236a20c3c00f001a002c017802b0f2624642c485e9030e1f2c47f4187801a003c0058ef50f2624647788913005e00ac2c485e9187e168477d87dd0ca20f840e2842f05fa0f140c388f28f273bd43d98c851226381c68487f10fe61da43b38793198a026a684c3fb08023422703cc85122615a470387b300d601bc3e98ed51dfa10045fc87f10ed2186c31d809a9c0f0034005800f1dea232c036806b11fe381c1bd890f063a0f7a703c00f001a002c17f88dd11aa00a400f802d06660cd41058205041a036407088e705fa3be436286c104da23dc45c821f08ae196c34a868108e2381a642c00f001a002c77a88cb0f6a01b4014802d1e020e0c1bd88e7121e0bf477c86c50d820c7413688f71172087c11f84570cb62e7c34882990d0232144674f01801a002c00787b500da00a40168f031e020bf436286c104da23dc45c821f08ae196c5cf86910d02233c39886f90de20b5414c831d04a53c06006800b001e3bd446582ff1e013c0e006800b001e3bd446582ff1df23c065f688b49df300a40168ef89dff082c3414efd80d601bc53a86390c353bee017802b001e00340058ef78b12183c31288aa9deb3bc44898ef5001e0034005831511de0c5c47983d51dee23fa77cc2fd04ed3bde007800d00161f2c64d85e902a62de42f088fb0bea22aa77ac31711e60c544778ef38c423152778c7b31dd73bac31e863f01363bbe3b48eed88061fc2775c00f001a002c3d987f30fde1cc43b087690ece1d6c45c809b120e06f43318b030b3d3ba66ec8855041d3b9e32f866114953b962b0855f147d3b8e3f8863f0c7a100c04d4e45805600a47224ee1803a3af445c4ddd805e00a403784c11bba131276fc70900393b7622c845314813b6e29885e49db300ac01481cf021e051a76bc02b00520dac0a382dd039e026a76ac00d00160f541e283269da708345d943dd80e601c439643db87b60f7403b4ed1879a0f3c64880770a1a1f4a767c2b107793b3616381df05013b2e32c8ea50d013b263418ec78f560cca762c4eb08b528fe1028a3e9bdb19b46f64ec18cc20c143d74ebd8cb61cec75e868e9d7f00e47604ebd8e761f642908ebf00721f6c75e81ab0cb61c247328837112e1a042908ec3886611da760ca511d693afe39d865b0e121e2c24786809d7b0b3464f4b4f969e165a75dc7bb0c7a1dd43fc4eb9836e047275bc66f0ce2233a75ac5211d6706ac5164eb186aa0b341ab4eaf81a20c1c19a4a9387a62a4a526c663149934f63da8d3c9d5b118c7374eab8026005401e4ea98c5a2c6a753c7590d693a9622585809d47029404f84a112c93a8631687d89d3f082c5d94e9d8aba173274dc0c101f13a6617d87a29d2f0bac12d4e9583b20a8c1414e9381be04b2748c7090f213a3e1d386d30fb53a362fc85fb1b293a26251843f08cd3a1e1058bca9ceb1f645e6873b14192d265a486f09ccb0294051878e9cbb0fa472dc7430fb539661058e1c9c83198c5d74e358f7e165a709c26104ba0b041754de180c6229a0adc5d30b96056c0ab85f3148130062f985729757037c2bb48358b5e20d248fc803192a2dec457c6030e1e1f1a427c31f115d20c664a8daf16f5200e38887c889370b2c3e28dc3138a256449288e9133a061c40187850936213c310862b0c5220c44db85ad0fb6247c4d98d6106120d5457d8cfd01fe08a41108a2d137a1efc2cf846f1c4a0114080849d089a202248fc625137618a4315862112b2249448f8751145e21bc7098bab130e36fc6004bab8b5a0e1c0228d4b04be1a3424e849f0c8a19fc3e3491f8f860d244ac8925073e26f448f8de1130d247e1c38045123e0b14167825e923f28bc625886f155e384c6d3483192b22494474899d0fb6247c4d98d6106122bec67e88311cd608a41108987137a38c43c189b8923f1cc448f89bd0e8a26fc60087c30b6a165c2cd847b08fe046408d88cb1c1a091417a83fd05260b82427c7dd09371e144ac892511d226741f583e707d226cc42786210c4a18a43eb89bb145e312c4378aaf0f86126c4c383870b622eac4db80451c26369c12f865b008a1a3c23784710b3e36d407f8311025a02d43d74e1385d60aa43e44bab8f86247c4de8bab180335944dc4bab8b6a30042cb491f8f86256c35f8483123e2efc2cf81191195213e1f389b307c223ac4ce884f0f9617a42ff89b91756396c4c34bab8b5a32546d787d907d6331c732484f8fb226dc4ac892511d232543e58603109e1d3c7308d94909f23a44ac8925192a1f2c3018785137a1afc42783e907d620dc6ca88c90ea61c1e38387c8909f1cc43a589bf101719b441742cb9b86270c4e281870596202c4dc899d12b2) (ReplayFast.packedGroup 6 0x16d42c14d878f9601b2684cc21003901b60368c47801e003400588ef878a23fa33cc02f005619e2036c8ef00da23cc77a8c471226003c006800b11fe0f54465837b07ce237446a8cf90fb62bd47124c47801e003400588ff1a12311c48c4d098016003400788ff07aa003c006800b1196244c06f837f07ce0c2446e88d5003e0cdc62a87db15ea0d541a981d7035233f40808a2d1c4e38ea623c913005e00ac007800d00163bdc62a4b7d882e0d1a0d0c435099d01b6005800d001e01b447f81a10fcf32643e541a18c6a0682036c06d0fce068246fc02b0052106c20b81468fcf1ff43dd8ee2834301b44778c5d001a002c00787e71196237c0d087bb0ff10686007800d00161ff447f830111ba00a400f802d07c20fec20f842306a60d54479821f0f96325413683a90c0617bc45a81a11c851f9e0c3802b005a0d1c3f384170fe92d3e1848356929f17fc61047e7830e00ac0168427068d01b6007800d001601b420280970f7618fc3f987fd0ffe23fc00e87e70ed6253c510cc991841253e3e58097001e003400585e90bfe178448c81b7129e1fa62cf85b509151f9e007806f120e139c3f4406d80da100c3bb800f0ee6003433b81870f6e1f7c3f38c4891bf061c1bb837b1a3a23aa3f4c7e916c901b604d800f001a002c3b3801d0a6614e4036800f001a002c62487fd11fe30843f4c00f001a002c2f485dd193101b604d877100de01b43ba800f001a241c00588b90a6614dc29c88ef11be01ac1fd87e30fd223cc5108309154a237c007800d0016179c455855d12322d3c2cf85b70239061e007800d00163b54487831511960c7447981871afe22d20c3cef116fa17a4005800f001a3b544878f031b0e2fe43108651038a3c5418a8d090ffa311c18e8187003a1ed40368391085e1f4417182f10f1a0a6437d86f5119d361e005800f001a3b544878f03188e0c54465831d11e61f1417f89130596318c3ec88ab0c423bec47d8d87192623126c3c391063a1ecc46f806d00d601bc76c811314423c342cf85e70a5e026a623cef10016003c0068ed5121e0c7447983151196061c00e87b30f6a237446a8731188e0e141c188e71e4a244c72e8cf90e761d0451789031032090c58780470d7a1b0c2378d86988f1cc45be85e9001e00340058ed5121e0c5418e88f31e061f140c3801d0f6a3c9448982cb188e1cec48c89031df62c3c60e86c311992df67918b7911f6002c007800d1daa243c18e88f3062a232c0c3801d0f661ed446e88d516fa0e0c4738f271e4a244c67c8ed70e761d044818243161e1af4361846f1cf623da76bc00b001e003476a890f062a2df47938f2512262b9476b4f279e46238c5be83770016003c0068ed5121e3b6418a88cb0706239c3988ed70a72044c786809a9daf237c035806d00de002c007800d1daa243c18e8f2311c60ddc76c8a211e062fe42f0891318c622aa5becf2311c6002c007800d1daa243c18a8f0316fa244c0898f2707262fe468485391dad3c9e005800f001a3b5448783151e4b3c0c3d987fd1a121fc25becf2311c62de447d800f001a002c76a890f062a0c7447988df00da01ac03787d509360e5476c8a21188e318c5be87d8988f002c007800d1daa243c18e88f319f2061c00e8e5d062a311c4654f2396f223ec007800d00163b54487831511960bfc6494cf987d633e2623c741188d361e6c388f69e4333643c74f1f9bd23c660708574988f237446a8a2d145e003c006800b188e061c00e82ff11ba235400f8f191c4e1c3438587af16f638040708205066d3c763a08f1b8c521f6278ccc4705fe235400f8e270f5e1a0c1028e009e2f0ecc14c4f15801e01bc29885d509c93c0e007800d00163c0a788c2411e1f0bc41704c47801e00340058c471dea23fa623c00f001a002c76a890f188e3c3c5fc4c478016003c0068ed5121e311c0c3801d062a232c18e88f305fe244c0bd8f1111721cec3ec8efb11f63c4e06c83349e23002c007800d1daa243c1c88187003a0c743da806d005200b4121827304da1b0c17182f111ee0a642a687910f1e1be437d87310de2233a787c00b001e003476a890f030e007418a88cb063a23cc3d987b50c423c3c489817b0fb21f741c887310e760f8448182430d7a164c1b54f0f8016003c0068ed5121e0c543d982ff0ffa342431f863d0c6a1fc404d88ab0eee1dcc2b288b9154a241a785c77701352df65be88aa988f002c007800d1daa243c1bb831511960e14471802b0052311c0898146988f3c2c2d08377001a003c0058ed5121e0c54465838511c63b641c188e7030e0074017802b038a04ec786809b1e1e24642c485bb0bd2311c47b4f0f9e16168446f806b00da01bc005800f001a3b54487831d06ee0c54465838511c63b645108a5f0bd217ac4558edb9db61782786c23f07fa0daa785c00b001e003476a890f06ee0c5446583851c8a238a76ac00f001a002c1a48ed51e0723fc78187c89e132464783c5b5187d3c0e007800d00163b7c0c3c00f001a002c0c38ef5100223fa77acb9b0f953bae5168e1187da33f43ed4c25852a1bc25cdc00f001a002c2f485ff16f2246233cc60f0b11061e3d981871dd6244a2b5c40518490cf631e809a830f3bc40c38377001e003400582ff11ba235400f833d16f223ec77a88ff0ad6239c1cb839d1196231473080df1736)) (q (ReplayFast.packedGroup 6 0x1b41c588cb072623141c888b504163cf4017800f001a002c037402f8016003c0068f3d005201b41c588cb072222d432d8eff0056244c37c8689030e3af449d86ff121622b446783f504ce00bc14a875f01363cec1de402f80da002c007800d00520e2c4658391116a3cf449d88ad07ea1f0c3448187049e00bc165c11b06e9026e03683f50f860e4414a875f05ea0b843cf87a306c21294365402f80da002c007800d00520e2c4658391116a3cf449d88ad07ea196c77f802b12260e4c46287c30d12061c127809b06ea144c07f802f1eba04ac09780df008a246478388cc84cf109c014402b80da10043e1800f001a002c01588ff0e121bfc48588cf0ffe1d6c3f8402f801e0034005865b119622d4105806d0692237446a802d04ce00bc34887db044e21fa133c00f001a002c730806f867623fc06f8266805f237446a820b003e374406d833a805b1f5424d402980da1f0c014402b84163d22014c06d030e00ac016891308020dbc1b682cb067a00a43f887f3037e3c2a014c21f00da10040178029001e0034037800b0ffe23cc45c824f1622026423788de91e73774017802900de16343fc86af0eea237e2ad84be867b01b4016891308020b2c0c3836f06da0cf43ff86c904961a843fc81bf1d76026a19ec06d005a244c200800d00560b2c0c3836d067a242c35f824f05ba1fc219ec06d030e10041b687850d921a843f842cb801e002c006818700da00b44898401193a22e432d836d043e0dbc348873100da08fc19e402d859600ac007800d0016237c01686c50d863b82473cebd0039237e007800d0016237c00e8cb10595237e007800d001622d43c282cb1e7a01b40c3800f001a002c46f88ad07ea0db410f83bf1196237400f820b1cf6398464a825b105221d417582c505861f6a46fcf3d1276347447542cb801e003400582cb11fd00b60368029001e0034005802d04e63be4121821f003a327c45c42cb80563cf4165800f0016003446283d511960f144798f090cf30c0c5b3449182360dba165c06d1db20b2c036818708022fe43fe836d0fe20b747b342cb87aa01b40c388df1b55099e33c891880d705cc2f0402b91ee00ac47d800f001a002c036806b1c8a231422b88dd11aa003c006801f0016359447f83d51196037c79f85790aee13ec30087a91dca2a62035c02b00da061c035836f022616f2035c8f711f6115c007800d001601b403583f507fa0ffc20081730136099c47f83d511be16f2133c00f001a002c77b8ae7115615742fa857280571244007800d001601b401583e10802244c3ee8625120e22aa015cc3f001e002c0068b9d118a347447b806d030e01ac1b7836d023616340e988e7122600ac47f867916f222ac2f48625078a3754479890b0596200413348e780da061c473836c973b3dd403649078cf223fc015c02f00562e743e548e78fe61fe43ff86a10d8d124603681870052003c006800b005a12444738273047e090c77c821f1172007464f865b1e8e244c348836f0e62046c04d863d0ff112460c3802b005a3d8c47b8f691e7a003c006800b04163dcc22b891909222a5c34189030cba3ddc467449184160ca412a88f700da061c007800d00161be47bc89070dfe23fc4008491120636a41b7836d043e092c12d82e319fe10bc0d8809a9b530ca403683f5080223cc6d48912892301b40c38491043e0db41f084011546244a7bcc00b001e003447b84571232095403681871eee22e47bc836d043e1246588849104b93de603683f50802126c4794f7791ee01b43ac866d0d6a087c12e804511c63dd62db8e449ee7082c007800d001637bc3428ab30df2196432e8903119e1d646f686b508de087c24c825b1edf14f417187a09ed33cf4007800d0016007468e88cb04163da43848f6e9ee3113432f86849edf002c007800d11fe3d244654f6d878a22b27b5c8d5003e0c1c1828a4a9ed3003c006800b1a3a232c10581870d0619643db433d8ff206fc19e4f5188161fc279ec00f001a002c79e891906ee3474465838511c616dc005800f001a0ddc68e88cb070a238c722806c967b1ef459e4d1d830e347246fc06d07ea23cc006800b001e232c46f8dc29e1700347858f509ecf14e404d4f658eba1bba7a3c029005a09cc10f806d001e0034005801d193e3d1a79ecf6511c60ddc007800d00163cf4465838311ce237c03687c31ecd237e0368029005a106446f836704d93d9e03681871b553cf6007800d00163cf27b2c00f001a002c1c288eb1e7b0f5479e4f63868e23aa7b0c5dd0a721bba7afc7710c721fe27aec19d033e1f727adc7f90f2a1fca7acc3931eaf044c5754f5588161fe27a9c2db049d3d4616e824e9e9f087c1ba4f4d860e1eba7a5c7ff170d3d261e28a9b11e53d1e20089129e8b13ec3264f43861a3d062b087ae9e7f115c5b187a90aed3cf66b288fe9e77176c3794f398bea1f2a79bc65917853cd62ae85f50ae93cce2a6878e9e6316dc2c34f2f8d821ad2796c29507793cae290868e9e171dd47854f29955e08ca793c295081a0ef2792c65f10193c8e32d88b89e2b202475a4f038e6a2a1a77dc24d0d793bde007800d0016241c693c6ff1a4d3bd63a58a2e9dc7082c76bc37b18353b561f7835503521f7273dc7131bde361e27b87c6973702cc0ae406d80da2e6c6c34e4387de38ee08183549c4b) (ReplayFast.packedGroup 6 0x25dc33a867311523b2c3d08d470b1a37e43658f9f12be31547c789629f3f1ed43d8839106dd37e60558f97130629844b98ebd12f602b431087d90e621f7458d874512ee3b2c2c68c950f4219d41f087510f6a1ec448b809d0116236c3628957049e16d42dc8e5f06ea25ac4a9895f1aa217fc1f78df90f8d3b2e37c87c894c33b2c4bd8a6112ce3e5c4c186210f62196405680ab014e022c04687d90e623e7c2c0896b16c62a6437c86ff03fa1e8c3d089770cda19d4339848b0d9622a42ce811904a63e86213826c9f3f01a47c54f9b92ce01a42d4896b1f161602765cf97130618845d14a619f3625dc37f8ecb14c13e762e586d10fb13e6e33689731f2e260c75e897b0ce619d445486210f6202b40558d471f3616042c280c30182179455086e90dd6128c3d04f9b8cda25cc75e897b0ce619d445480af0cb2245c05680a7013a236c034896b1f2216942ff84bd098a11bc3628c950d1e1a544ab8b1b0fba19443a882231cbe067411a4f979f2e1f2a6f0cde10a9d3e66452854e9f2f022c044808d0c6a17bc4b74f958bea1f1a7c9c5ff16c93e46221846a97472e8c3ec4b758f62022c044808d00d218842cb859b0c4a2dd4223896f09ce178433a80c711513e3e0b886ed0bc93e360b885e4986302b405586f90dfe30c27c5c44308cd3e261348a9697fb0c041818bfd12bd204605480a7071e053a189c81106253e1e10f86b88d771ec435d4f85870e01140964c79870631e27c1c7c10f6d3e062f0896e9eff03d42c24f7d8d0a1eac19b4f7b810e218c1184f7985fa1e7a7bbc3d90e3d00363dc800c9eeb1bec36e4bd18b522f4249bca2b126d3dce4e389e7077627827b5c3711ea60dba7b4c2970de90f261e383c900ed3d9e41b88c89ec70c8c192890e9cb70b0c72d4f498f660ef40cb82b100ed3d1e31b816d0bc13cfe2f285dd0186162c2c14f3d8a1e065c03b4dd38ac6374a79dc7bf09062aac71686bb1a1e0434338803e9e470c3c3d74d678c4a1694631857308b2115c74e87dd089e19340d182d1147905fe2e985cb034605fc6b34f178d823c2e12086b49e131c4c5cb456b8ffa2c34776856b1df13c1e20287f29ddb1ff43bb8eec9df3257c0098011002a243a77bc783155606fc08e4ef190020bf43d34ee5863619b43d9831912860c5418b8d3d0a06111435986bd049a1b043974ed98b523cfa768c027004a1a1a759cf4306162032755c67b1d8d2c961f38a3706a61cc459248c592a6004c00a80111189391e30086509c43064c07c4e178e6626fa5a6c4b3169937f61f080ab014e0f1420b840112c6257c6168a9b06a607f4105821f04da255a6c1cc5912f5355e336876b105d002e0058ed09527002c54943db80160f6a6aac00b1d55350e0058d8286e7002c1b94d418016391a5a1c00b16852d160058b449a73002c70b4d1d801637f2653c00b1c4132460058d429907002c6aa409180160242640c00b1a81023e005808e807b002c01e494b8016252a049c00b012500fe005803e988f002c69c4041801601024a1c00b128530fe0058d5695fb002c6484ae18016329a54ac00b15292b360058c8094bb002c57e4a5b80162b8252bc00b15991c9600587249483002c52e4077801601da3e8c00b14ad1c7e005871e8f33002c52d45099152290437c87d11d66320c284801d1a3a2e642c445098016010461f8eb31906290437c803b188e347425f85090f31320e00587d114823b842c480410f6600f40c98341167203e261fc00b1d661f4452088a9190612cc2c48b9903261c7c61f4c838fa2290437c88a91db2320a770c50d08cd3b663918b9908ce1622641c00b119a1ecc3da803f00820074363854d19061af2759c00b0fa22904454858108963acc57e871f003a216c4674eb38fa239160c985848f33002c52080930f32156a703c7331751377628184e69b5316ec07c4d1d80161ecc3da803f0082112c25986810d723c8a623c00b0f0a1f4452088a91b0630fe15d872b192e118c2c085890b760d0407c47d18fa22902542c6211839290600587b3007a0104520801d150a17a42cf8aa10c4230744664a85950a1f4a5cec4ff09c92de61588f16950b002c1ea841d084e0f144a54a41801622a4570461b831a05ca2bfc709152d06560ca861b0afe15f425e4a3f8e6228da157c2af0531240e0058902922716942ba490b8a323aca483c66d0f721af2481c7310e76250c45c48fb8b72053247bc66d11e71efc35e48eb875e238e0ef823291bf11642298a3e91bb183c73b44a58cb61f9c25288d511b9129654b8927094923766da8a2d04b60aa452848d5844e385434847e7841212961018a40867b0e441fa8a8484cf002c01f803d05fe0c04181890f115a1ef4529406d840a0c1419b40298802007e1c8836a80173bc4036802900160e4c471400f8cda1dbc612400b80da00a4005838b11d500363b587f08017007c0368029001e00340058391116a379c45683c51cc223fa015c6c1161d007e005800f001a01b4015890300523cf446e801f072222d4105833b06662a6c06d87ab115a1a0c34284f916f63dac7b888cd188e2c7438488cf1216061e3368e068137122c2cf402f8bf61f2a015c65b00523cf4036800f001a002c1c58391119622d477f802b005e026c45683c50fce23fa04dc02d122501be31787dc805f003c006800b0052))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc26284470b3636f4086895f115208a433a895712ee1b14399897a846b04dc4bf80c90d12022c033808d00d218c400b8bdd018e08d42f0821b09ca0f2c15786f28c6304dc4bf80c90fa61ed43d88089191e047211ac13712fe03243e980ab014e04644af8229125d076e3f4896b0b4a188434487e912d61ec432c808d03b6259c54c857f046a165a2bfc447091508d634487e9011a09a42de86750ce63eac45441db975e1fa44b5862100d23e443d88659015a02ac053848d0afe07f411a868108a618c45308269116619d4339820303ae076c45489570d2a11bc25f859f11ba0464136895f06ee0d5a530c7310c4204dc4bf80c90f622dd453048b3891a18c429286210192196448b809d0116022446d808d04d219d433988a9015e2024406889108ee1a541678c4b0c4e31fc4b786e90bb918c631087b10cb2245c46d868f0d2211bc290847703ae165c4488269101219d433980af115108d62bf87e912d618843d88659122e027446d86f9055608d4347869108de14840eb859f0b2e16e413489530cea19cc63f88a90232257c1178e30846b04dc4bf80c90df215fc155867f0fd225ac48b80ad0156027446d87310a4a18c402f870b09f625ec2b987a117721b142b0898312ae18ac3a88203046918c6292857f0cfe1be424687e912d618843d88659122e0274686869508de165c63d8891116631fc23b8a2d087a1d442b985eb0c6115fe24687e912d618843d886590d0a1a0c22c84530afe1a54348846f0a4211dc2cb8c7b112115fe09b897f0192196434186f90fa61fa44b5868508a6116424687b50f62245c04e821f1a1a1a3c2908477154e31fc625822f0afd31fe09b897f01921f4c3158c7e9a1b0b3c6868df90c56260a6fcc13712fe03246a3c6f915593436292813712fe032437c87d3122e02745168c7b16ea31fa63dc13712fe032437c87d30b72254c63587e912d6027446d87870e1a37a43c98a50975f1fa44b586210d121ec432c8917015a02ac04e808d01fe06a42cd859f08de111c24584a90d1e1a542dc87310a4a0b3c4a98c4b10862ebc342868308a61be45c787a1020e25ec0578c590cea22a25d7c21f0fd225ac48b80ab014e027446d81fd03ae09c4719895694b31f4c37c87191f11237634487b10cb2022c10f81f50d22093c12987310d8a0d9c4bd87f9193e260a3f4c0c90f6201a43f484431f1623742c28a590cea22a40608aa1011a022c04480c911ba16143f4844314b219d445480ef1c1a1964336897308961a14105895700ce086c0348f8b0156029c23784a31622087c1384a5992ee237403487e91f1602b40538a59098611bc2418973175e29c44bd4baf80d21fa47c588dd015a029c261848312e611bc09b897f0cb202b40558baf0d1e260c39887fb0f4929664bb80c911ba161403487e91f16112c3d884a31542165c0608a590d8a255c46e87e9089604dc4bf80c90cb2022404686810d0a1be41058bb912b619041e58d0c94b3216c4bd48dd80d229643f4c8dd026e25fc06485890b022ed433a8673115203ac4a9808d011602240778e0d070a03043d887e91a8e1ff43e986e517b737f43f848dd826e25fc06485890b022ed433a8673115203ac4a9808d011602240778e0d070a23741818ba094c331ec4c1492f9f42255a2bfcc8f12bd07be08c8374826f03243d880ab014e29842bf8df9125e16942d88f9b12d6254c3c185970b3639bc6df80eb12e611bc22384a3026e257c45481ef162209dc5ed492f8afe24bc4b5858114c2110c2258df90f62196434086ff12ee19d445480c10b3524be2ff8569125d37e62bf858512d617fc2d2892f8f8e1bfc4978976971720ec071457f8b4229840458089011a37e433686750ce622a42bf83771f0238345c5896b1f56254c06f8f3512de29ac62d89629f571ec42dc810d01353e9e38987c69717023404580891f0238340338df90cea086c5c58673115229842c480c10fd13e8e38985f90f8d1fa6339866d0f621fa25c5cdf90cda25cc32c80ad0156029c034844b1f161a0434284b30df21c24105897b12ae2e2c3d04f818b4237e43398675115201a47c0892f0b1229662da8f8a925f15fc53080ad0156022c044808d12d63ce44b785dd0dd21bac21387c90f461c244bd457f8cda25cc339867511521ed432c80ad0156029c52c892f1f020d1c0fe857f0d061a144bd86f9089616244b58a9912ce1b1425f8c170f413e06530808b0112023406780c301de17844b58f3512dd24be53087b501160224046892f125625ac06780c31e6a3e0252cc66d12e619cc33a88a9015e1b3c53087b50f621964045808900ce0234706821b1f461c24389871512f63e9c4ab824f070624ec105868511aa112c52c8fab0866114c34a896b045216244af80c106e13eae46d809d104a245c7d582231019296652c833a9f57245c04e88db104a2dec406885d060a3ea614281e69f4f22a43d880ab014e022c046827704da1b14129848b1f4b04642cf4fa38cda25cc3398675115202bc5308659122e02ac053809d0116022446d808d0f8e1a0c3408c0f041a081422584f712ae09b410f86950866292c5bd86090bf625ac4b78f978b12030c2f04df98cb23e5a530c65914c237e43368f9792ee09a47c7c6ff0d0537e67cb898314c218843da80ad015625cc75e897b0fb21f74398874507c2) (q (ReplayFast.packedGroup 6 0xe145d0897f1cc2325447589571cf62094760820b122e0cdc3d780d11e492e86046808b01122dcc70687d511d6370c5d04ba5811a022c0448b731c1a1f544758dc312c62e941e2897e974b2e94046808b01122dcc70688eb12ae303c1058ab309f2196c07e89530b62245c04e88db192a398475e8ec10f5e2dec03183071496229c2198f710d1e1d3c6e8854f039218ac32a4ba5811a022c0448b731c1a23ac4ab820b01fa254c1c28b8f8f5a0cca475cb73122e027446d8be9073e33e463a88eb171e257c5d2897f1c7a2ff45174ba587221a2405580a9174a1f743ec83e10e7631ac2174ba5819202ac053808b0112019c032808d0c4218944b787c30bc217740b980170232086c2cd859f04ee12a45d74b8f97d20234045808916e6383418188eb0cb61ebc63a80fd12a60e147408cf9122e02741f38c55146e0d5457d862519fa1d145c78a2d086e212443286851ca23a541d748eb97d231d407e8953011a022c0448b731c1a0e147408cf90606095448b809d12e62e944af83e718aa28dc1aa8afb0c4a33f45168c4b10922abc72888ea974b2fa463a8cf9011a022c0448b731c1a0c0c07e8953070a245c05580a7013a019c46d839116ae2e9436186c103fa086c4b3897b066e3dc40ea8e5d01a228c263ac0ab014e18a458d8c550fb225cc4af874116ae1b044bd4be992c60f144bf8be90c522c6c3ec89730e8225ec3608c750f912fa6046808b01122dcc70680fd12a616c41c283c512fe398464a8255122e027446d8be30f921c4c031882914a2229c4318be912be0e441fa831d193a25cc7558bfd145a072431586550fba153c24ace1b092a124c3428695040a08c25fec7510fb60b3463d4be9870a245c04e83011c863baa5f1ccb112fd21461068332884b15143a0878a81fb0234045808916e638345f1842517fa25ac08f8917013a236c07e895f06f633ec5f4839d12ae082c19b80e101b2378c3d78e271082214408281cd1d622c045164be9811a022c0448b731c1a0dec5fe80ab0152029c76b81fd0416255c136821f06ae03fc66b814681fb25ac5b987d5015602a4053806700ca0e4c5f481130f86051c2dc8aeb019e03f44b38963002e031422b849b04360dbc2bc8ba504ee0f842ff89730d8e1f6c4bf880118ed2ff617f8bfd060239544af44258b6e0234045808916e6383405480a7019210925f1c08d011602245b98e0d0152029c2d085a5019225ac212cbe717c6257c1808e33073a10944ab4e338152029c5b3815096e704dc5b9895f18ff0c543e187b696e731fc5b94c8b8d061a041348ea498ff31fc3988a371c6531fe1ea897f191617a476581370dde1bc463f8c551c670efc4b14c8b87aa322a6fcc4830979360e32d86809aef006407c4c7f8116022404686210c4a25bc63f85e09a1b13ec27a8656991318ac6254c7f89c62ef263dc65b0d2131be2f58650983f17bc5b74c038e1a2dea5e3c27704ea07a410d4bbd811201945de8017052e05ca5dec08b00ce22a40b88298975f11142454ba38e321f4a5c2c1d70d052dd66f4881a96cf033c19a80f512b517ee3e18c888bf317ec2fc8a5096431e043784a7d802e05ca530c6090f9529660a8814f018203f2497c36f1aee0daa46ec6f90ddd1fa63a18c028dd30e4464e46e38f52197c33086e30aed1b9609b85e10f6e0c5c63746318a3214943c5444789c617721a2c04b0261076e26385dc8293258c18e87c30f6e04de3f4896b03b6259c22b813712fe032432c814912f61a0437c88010fa505263f4896b03b6259c0a489730cda25dc32c8b8483b7076c0a4897300d21fa47c880ad014e131434c84bc83b7076c4a9814912e619b41a282690fd225ac3d88659166a2f1a1a2c14912e6043453e41db829225cc33680690fd23e4405680a7023e16f424184bf0d7e360a0a4c13712fe03240ed89831a8e052454b826903b6260c09b897f01921ec40458089011a298c3fe87d307aa1b945ed8e0c83b705240ed813712fe03245d1897b100229620a4c6890fd225ac09b897f01921ec432c80a9014e0194046814912ce15fc5b184570b3a1be43e98447021a0d1407e842702a1111e3f4896b0b4a04dc4bf8953172a08d61c28b6701be2c820a4c7e9046a01a47c8813712fe03243da87b10cb202b405580a7097a11bc2c98695043e05243e9842706e2257c114895704da07f476b895b068b04dc1ea897e829319643f480691f2202b405384bd08de1a5434782350b26111c2628689026e25fc054863112a6053c0a483450cee1c6460f43458fd2019400b834501f918c63f4896b0df22a5c0eb86590d02114c22c848d0b4a022c0448067011a01a4318867512ee1cac3a286c51306255c31a820912de1b8c5de46318fd225ac37c8a9703ae07f432c868108a60b3c10f85a50d1204dc4bf89170156029c04e88db0cee22a438c80af12f61b24404873d04aa09b440d885f145a0ddc02582310797040c0e4812e846b076c34480690fd23e444b5813712fe03243d88659015a029c04e808b0112236c04685970b3611bc223857f0b4a1314347869511ba1cc41e58953046a1be434084530c6219d438c86e9115225ec2ee80af02321cf44b7895f146617ac459c1c90ca118c6398806700d225dc39587450f2e31744c143cb8cb21ec42cb846f0fd202b434a868f00d23e44053808d0d12) (ReplayFast.packedGroup 6 0x1be409bc68116c6112c110896a813b03f44c18709186225ea032c09d12fe03f44c1806512f61ffc61887c882071d6c3ff83fb0fe1027604e806512f6040c4b9865b01fa260c0648bd30ff61f4c37c8c8a813b0324032897b01fa260c04e810312e6196c5e980ad014e0d144b38137152e1a04134844b098a1b144ab8c0f172904de07e813713050d164b5806512f603f44c1809d020625cc32d8b63026f1be45dc409d92fe25ac032897b01fa260c5bb87ff1861019604e897f184203f44c1810312e6196c04e897f0e121a04225811f0116022404685e90bfe17bc4b5896f0b1204dc03287bb0c6a1edc37280c501f1052600b886c813b03f44c18a6307aa03f44c180c91a8e023404580891c1a027408189730cb61a0422580c9078a258c1818e76813b022c044808d12d6052439883451c1a1a84081897318f6196c5b1878b0f1a1514160809c8d4316c406f82350b5f19fc19d434582921cc407e898301920ca46a3810312e6196c3478c7b12d62a5c5b186810f161e345c284530a8a0a9c12b820f10aa0a86447847682932e5407e89830f761ff45ed409d820625cc2d880df00da245c04e88db181e2a5c1068e231c62206c0e48344820705244b3810305421b0c35f8957070e16bc454897f090625ec07e89830f7204dc35e86a1015a029c25e8c0718b122a60a4896705421afc4bd8103129e25aa436c1e915991b8e67885728d4325ec0458069089611ac5ae885b003625dc5ff824c8b5f1a8434f8b36854305244b380fd130602b405382a10ec21dac4bd897718b22e3c42d42a1826e20ba081c14912ce032407e89830f72022c044808d054225dc0818b610492090c4ab85af1c1a082c32e80fd130602b40558e870d0625ec37c87610d7e1e822d7c1370b5e319445445af88be0882081c14912ce040c07e89830f72047c09b895f06fe16bc4ad8c651ded16be47583cb86020d5a150c0fd13061dac0a4896701921ee408f81370116019415080190036117c23e8d150b121acc48380f90d860c5412642a181fa260c0a489670206299417f8ab112be0dfc4758356844316045da8588829305244bd854d020603f44c187b90442298c3fe82a10f161cc43f883e108020fec4af8afb12c50a86046808b011203f44c187fd07aa383453186fb12ee37f40064221879625dc246814905421b3412a897b12fe1c242a6885b0f16115439c82210f210f2e246814905421b344bd897f0e12153407e89830b5e257c3c58791058a0f2a2d7c76b0f7204dc121840100521af42c987f887971b3c0a4897b0e121534081868901fa0dfc37185af093e148c1e58c768dc7260c1bf86cf0a9a16bc3448c7506ae0bfc53242a1829225ec4bf870900ce01a4397854d0b5e032407e89830f7204dc046878b0f221cc416286b308de127c24c804508aa08845de89768443027446d8bcb16de0a9c3028a4e829303f44c187ff01fa260c3b085af091a040c3dc8137015a02ac04580690f4a1e8c36086f912ae0e1c02282210d7a0a84126801b03e6119c12e8209029225ac5b184571bea1b8a150c0ab015a03f44c187610f4a1b044ab87a30df20a84341868116c6082c225896b12b60c540a442a181fa260c32e8977080200320a4c0c901fa260c0a48580844311bc02283870b5e040c06480fd1306097424e820b0896115c4ad896b090e1604436814994ca09a2081c0fd130605244af837f16e6259c2d7821f0f7204dc5f486bd0d6a11bc6e186c112ae08841128045093e12742a08547089a040c150812e8207245c04e88db0206040451842a18b5e011407e8917013a236c0e481cb145a021c528880911020824080830d1a9604b41aa82a101660eb41f94dc3843e04dc07e89830f722fa435a8b7312ce1a244bd854d0d9a09546e189770df62f2c3c58791170a0a9c1678233107e37e643782e89b87087c09b80fd13061ee45f486bd019202340348dc30df22ef637786f1088a139431a8bbd0bc1370e07e898316e6259c2d7897b0a9a087c09b87b917d21af4237814912be0dfc24c844d0d6a1b3412a8689122e236c3c582cf090e2e14119885f101202bc75788a91a36256a5c2c661170931de48b809d18d531d648b809d0206048c32a863118d73d9c3ab4c0781fa260c0458089011a1ff400683d51bfa38325f4c0fd13062dcc4b387310ec21dac4bd89771743153440bc6fb0f15052607e8983011602240468ba1102e052418a831d1c1a24ec4b14149902e02340458089043e03f44c187b908020db41c58e0d174224ec0a44817843e02ac053806712ae2fa418a831f0436205a5f4c957043e03f44c187b9174b10045a84ba186ee0e1c1c2895712b6100418a8c9c966f04dc07e8983166e25ec3dc80ad014e1af43b5897718b2301c42d4b8f889613125b9c13701fa260c10f8b3712f61ee45b984830d721af436187310ed6255c4bb82570df61e325b0c13701fa260c59b897b0f722d8405680a712ee316442d844b1bf12dce09b80fd13062cdc4bd87b9179625dc5b0c76b1c512cde3dc8761166d23ae07f8aaa81fb0234045808916e6383407e8953070a23ac4ab820b171e2e944b9808d011602245b98e0d11d6255c1058917013a236c5d0897f192a398473d8ec1104a2fa43d583071dfe20343848f7112f62d844b34be991b60274046808b01122dcc70680fd12a6))) (q (ReplayFast.packedGroup 6 0x34e42cf4fcf87a6074a7e6c7710ff12b3667487ca843319c4337803c81f72b3407d80710431309e1c38c269f971ad412589529f931b0c35b4fc78eea1ddc61f4fc59ab6167a7e1c47f0b312eee2d28bba9f83276c4e589f9067a26927dfc6f30dde07e414c4ef58e9a3bd27dec39315d53eee20287f0989b31343f88767187d3ee612187c106e13ede2f085dd02d23ed626d80769f670acc324462f8c5e1f4c30b83da9d431f4c317c72307b517e62fc862f1d1b1d04750462f90063a343e545f99cba200c3ee8af50c5e28b42fc87ca85270a4c0094fb187c22b6a7d7c7770fe13eb61e183c100ed3eae1e783cd00ed3e6e1fa836c96bf1f6c57a8b5e9f1f1d743af80109eef03ac055406580ca3dda79ec0651e793d260328f488017019400543db80ca0f6a6aac0651aa9350e0328d4286e701941b94b4380ca2d0a5a2c065168934e60328d38994f01946534c9180ca3242641c065190532060328c8080270194009401180ca004200ac0650029356e0328d5a95fb019457e4ae180ca2b8254ac06515292e660328b9894bb019452e4a5b80ca296a52bc06514ad1c960328724948301945204a8b80ca2a2a027c065009d0146032805094ff019453f407780ca01da3e8c0650fa11c7e032871e8f3301943cc4f898abe15845194f8189021ada7bac06511b6004400a801300821ada7b4c0650c22183403b4f67868e084c01e4f258cba3e3a78bc2b7043536ae1ca8daa9e1b1fc45bc83749def14342878588879301941e44a9380ca2a4a775c0650e3e1bc2769c5970b3e16e408e4e4f80ca00547274baf80ca1f041b886b9175e1ad2762c5331d73179c55e85dd1d6f063c6334eb581820472759c7b30f6a1ae46878ea585ba093272bc60d0bc938f637a86ef05b20a62719c0650026004400a88ac9c531bbc71486f2907320e44204e298cea0b5c14c4e238a5e11142724e178036137c14d4aa98d862aa26fec7770ff1359e63185eb0aba1cec6b34c67836e319a2e8c1c10ba131c62d48c709beb011c24e4dd787c22be26e5c47f0b2d370e3a289be971f1b145c74b9b86fe26ca2e8c1b90bc115262a48455093106962e885cb034a2e6a6dac7670fdd367e20284031c19351e69289be9a8b045c04745278a4e395a1adc3e706120d6a69fcebd138134ae11f8b509a5308f41394d1d96f621741404d078fba1f642e582d10a3e2d7a678c65d1a51338e4da83091365333e28084e69917082c4d04c778bce17740c7817298eb01c430f4c67818e05ca62cc9ed0b47115c2d18c66987f01940088d54986f270470b89bc9487157c1028a429863301c2f385dd031e141c30f4c078a4e13f42ad4bff96ba179c2ee818f0a16187a5f4c23f06d92f8e2088bd297b718f43b887ee97a71dcc3f84bbd85be1df25dcc0650026005400888fe976b1304261850508d52ebe0de8a7e972b013413b4b8f809a09d25bcc2dd11b52dce08d859a91b7019446d4b6d80ca18fc6ad801300223be401f803d06e92c961848b2496d31c246074b3b86522cea016c255005905ee194817a96cf1b3c6954b618e063b4a4b9c7b1187d1dee19089728d7701940c580768d6f1aec35b47798ef202643bd415b8aba056a5a5c7ab1d652cee12a849a846b16ac11a47e7804a1f9a46fc02511bd05ee3ea817a966f00dc6da4b358142367a586c44316952c163da8d06960724046e54ab18cba3dd254fc5a31bad2a3e29c8d3e92371efc48d4a638f762c324c1c7651e2d242e052890a92ff00e475a497b8f7e2cd24bbc6711a8925ce3e18cce92d719d47b449078ed6241a4b3c3911e190a9621a8ec483cb0a940f2464985aa19224b1c52f175d0abe0fb8b7883d707ac157495f818e3ae24adc66d1d6d255e03280130022005445c49539676245e0328011002a004c4a148eb80ca2c1246dc0131a3922a6300857490db0e2c200836c90231f0c61b836c8dcb0f9c57d46a18c6a17721cdc625068b17bc326426981a20cda110c3150f86044c1c78370826f1f0c0898393125d03f600b80f881930c0c55240a78c522c6a04ec7b90f6d02360f9824c80cf111469e406581fa260c03287fd00cd022e58184bc80cf2f8c033408982262c5a033c06712f501a614b86f080cf03f44c187ff00cb01944bf809d0f9101960338967011a022c04483d51c1a01944ab80c90fa61be4034406580ca254c1ce80a6815716ec2c240a781fa260c046808b01120f547068b6d014e02ac07e8b69130502b611d836c8157033c046808b011238344af80a986020cd2053c06512a602a405385b902a1019e06487d30df2019c4ab8b9500d303f44c18b6d04163b22033c0fd1306032403380ad00d21f4c39586f9091a01944a980ab014e022c044808d026e25ac1108e0d16da09a44b986c70cb62a5c34081fd089609dc1ca895f06022d9c2c4426981fa260c046808b011238345b68c06844304dc4b5806512a602a4053839b151d04de056897b01921f4c37c8b9508ae16b42a684a108ae019448b88db16c637bc76c86610cbe011c06c8ce2815b08844b980fd13062a7c35f8967015602b43b087a30df22f4c4bb865d019204da110c0fd13062f4c4bb865d019201944a980ad014e08844b387d30df21a04341844b04d212f4262846f0d8a1a544ab8c0f0452256c4af81131021088607e898317a625dc32e80c90fa6) (q (ReplayFast.packedGroup 6 0x24284ac011214541d60208abc965300f42cc4a8f9652004249bd0952152119420b8a8f0ba242ac83a801900223b6c29c908520be24da83ac62108ca105c54785d120ea0f84853845f2141429e6a485e502e601cc0388f8b1c7941d685484170ba228ec5dc8465082e2a3c2e890a91476005400888eb0082241c4ab865b089642ac3f687e520ea24dc25984630b0a005400886850d021c2400e86c5116a082c70680f71d3201da49bc937214e119a855c5dd0bc23524842905ea153119420b8a8f05be419c8528a2b126e1ec404884b3094616140608aa0a0a7279c62d89c4951f2d7482990a5128e177454785391f22429e03a8e28928f2d744a350a585be357c71450a395f2234a850c7dd11a5427e00885311f19425e53590970bb942663ee9099143d3dce4ef8f731341426e84d89e49c5738ac4e2509d98ce178a84dc02d135d426650c8cef14392bde57b88e09a4334844f950798936279a20bd079082d425e5f584410125105e20b9095883a1f4a849c315068d424664589b4a11f126c83d4dc39b8626f2846c37b066941b64eb837b138941ae1c5892a882f41b420b83e10896416483550878dfe3a7a83fca170e8a2842836c63520d941ee4f0885b13c541d625885050ab141b620b906ba05206e484285dd09fe110483a4fe7943219746044d278022007225acd27119d105e8368b5d20a641dc22584171fce41fc83d84b50bba188429c906b0832291283fcb5d20a628e425a90870bc53f9e5ae905307c2112c7f390590bb941ee5ae85e49fcf2d7451c89478bca12d600a8011128e11aa20bd0771a162d74232809505be0b6c16985e520f612cc25a907f148a3f9c36483d51e2e105c136508b831a319a843c7e50fa541fe5ae85dd20fe100c3109086a11307f41365087889641ae1f0906aa10b030c8324fe7a07a1efc0638fe6a1073014840ca731a461a0283fc2d305be41dc22587a307c21f9482c4a73942e29cc50d507d9a461f2283dc46908da00644a35077896214142364d0b894610fc234446588ca174400990771a1641e61d890289a1711942e88d0b002541be691906e9a17342c83bc67520cd342e04a8d0b0036005c814817320ca01cc83ad05f08cd41ce14881faa0e3103420780129a17342c836cb5d20d941be50b86fb143541b61d885e4a0d71f74834ca1910b62872833c2df05ae1bc2685c01b08d62d740398d0aa0c316945004d0b9a16414e0e081b90bc5342e00b8d0a88cb414c23290610966025c00b8edb20ca1612827c17b13ca268482789e0a0cb062c0b9506389362792830c09720a6006c00b846700e605cc76d505f8966161282ec3030751177e3dc86bd03e61eda232d0530132025c00d85df09a614bc29884650966317c6dd84148bbf414c04b80991472105431980970036005c3e185df02e601cc232905b8966128c2cb50598c42415e3ee904ca0ab1a145b389bf041626aa829c3b11db541466eb904ca09f1bfc77f504d9a5a287a604cc091389412e8258a1e981330244d8504b936234d477f89c4a09328745078b9f1429411e2ff85728d4719c410a87b70d4607ea822ca1b1796285a821c65d0d09410674389a496171ee4585503f9436216c50b490392061cec39a895b117140f63df859ca07706f40db83bca07301cc03a83dea06f0f8c1f28a2ca06b072432881a9025d40ce11387490d2140c63368e3c9fe3004c7f8502f8e121a0a816c2f107fa10ba815c2fd0d8209d2521ca9914be15e45218572a0533b6c5f585e4a04f3b6c2f28beb0b11409622e84bf09fa1122694c2131a51408e2858a92a0431ed41a3501f86360c64800501d8b6e3dfa1edc5b7202e03d42c2850b07b5406e40d8046a03304342cf4d8d82ae363280bc0f51e613f262418fc8a02b0b6c1264fd596ba12fa7d2c63f1f493f163c18aab0c7e18f461f4f3b8d7e3cea7d2c63d11b5356e190831f0a1134864d78b879332348450d47e38fc618fc31e8b870fca1f846aa8b6d0f6a245a6aac63f0c7a35541258d5b0f6a0c7c80086bc9ab7092c1ba8fff0b2625da6aac3210022092c0f74b878fc618f431f8b8702320c8400884111e192e1e5c387e30c7a18fc3bb87610ed6356c7ea8e0d1c9e007474388ce8fc735543f18b3c9aab005c7d28d550822104c7eb4d559f4a0c843fc86af03dd1f8e3f187f91f8e248c800859e8fc7104420987e31faa3f5c6aa80930cde3f141b386bc9aab355434c5013863e023a808c113201f0e4c1b54dcb8b6a372a806c23f06e9402e2c38d0501f140260898dbf072a356c803c23f06d54016361847d1449400e178826c9f8b00542428fc49f031dd47c0410f821e0daa797c7611e5d400624380409f8f046c7e34fff85960dd40f78fc70432362c01e4ff38b5616a44c642cb88260b2a7f7cfef1fe53ff608d83ff06e93fa624483ff07fa3fa27fdc3911f713fe65558ff782320862688c7830b6a14ac6884ff58bd62daa7f9c1c10a720b7c7f8c011002a234a7f7c53903820b7c0094fed8896216a7f5c3ff11d60c541c583fd187e0dc27f4c0131fad3f9e10c86bc9fcb1dbc3b68c3e9fc71d8c3b28c3e9fc321644124fdf8c7e046c357859e9fbb1d843ff87f49fb7138c71e4fd9862a0e3464e4fd7890e122400880409fab092433880130eea340a7e9c315071a3ee234ccf75122e1a642cf4fd18496) (ReplayFast.packedGroup 6 0x1b2425984a3187633c63368cf70f7e38d45558637187e3f9437886bd0512192261dc66d19ee2d1c2358b5d00ea1bd457982931c79251e3bb82410d791a8e2f28c670b391a8683787c9207d1a6e06583b108961a8c61d86a10896251c854902921da18840dd84b308ce1b1c0398c67189e1a6c678904ca1333af44e94cf1a07e33c484c50b78c42415e8348f0f89621f62350c44b0d4230ee2f4850b08ce1b0c85b46a1928e112c85486a10966162c85d84670d8e1ddc12080750f7225dc14e8f0e928f41bc22584690d86301434046a381960ec422586cd0966128c4a390e121da3da4351849b20c627844f1865d18751a8e82686c90d461efc71a903d188e188408c90568d470c6415886a2a1db42a481490db0b0943962998beaa1c31b242258b4708d62d7403985dd0bca2bcc3108c67189e1a6c86b507b9a6641ea4a3c0cb20b21b32350d0a92052161431d908481971c9422586a10196142c870846681971a84065844b128e2bcc26d8d4921c342fc35f8a9320ed251e35080cb0762112c4a390bf0d8a1b0417e807300ea13fc23490cd0bca437431081531a5e031c2c280171f1e168471e86f30cb23e7c13c864905320af42db80510d0a07f4012826d06ee0e5c6168ea321c21f7486883ad125a27644ef89c71cc22c6c4188ed5145d43861d689e6928f1a8406590e10e621d7c3ae8ff1128e2b9485550e18196435425184b30d424394231858521ba138487390e10de21ec4875c59d0182311a870c58521ba138487390e1051238cc874ca930935439e33a82930de143962358b5d00e617742f286ef1a5e031c871c7b10b39338e0b1816d19c601da83bc49b20ed438603b829901da024286fc7c31eee1edc08c8675007943762ee90db0bc943566a486cb0eb22f9283bd0911566277a806c5e121561aec0618ce39c06023a616cc2d19c539361b7836d007a091461f425187ce272a065c0cb2192433c86a84b31c9a11ac03a8b5d0bca01cc6978017053a1afc36284a30762403412881bb0c6642cc3e9879520ed4036864900d1c9b40a472690db83764212806d0c9201943560658a5b08d11a6e3e087b70d360dd2869cb2705c1032e86a86210d420ec422580cb0966128c35f86c521b6188486990df180a413c86e50df8c6618dc3e18f770ef630fc4278c46a1bb1f641c58dc2a1a7112c826500d88d62d742f2807318ce3dde3e1859c819718842258d4908ce11a482680731cae34bc63381bb01963ddc36086332166434c3e1900c9eef435c36587c106ea1a6c6328f76a1b74134869d0d319e21f7286cc5ad13b1435e8269057a0ae33c4868c9e507ce2752678d0d107ce33c286ac6a1219a1b148668bff08c62a4c7bb50d393ca284450b89d50e8a28da678ccf113c143464e88d4f1a49433e2ee90a916b943366a484670a161772865c20b138543263078b46a18f0bd43d150bb8c7218ec25a50b3802205ca854c5dd2156025c5f550778f360b82350c6a120b312cc25190b4a0a335944fd46a19a92119c28586a08ef3082c82144b189621cec39a8a0c8963283c3a28a14876312c48599059076217a422590510ef2183c3f250598886110437a906714560ee42f381c120b11de61d8850b08da12cc83b90512166110c21f8441096224dc85490b50ef20fdc00a86330a7542a68548e34a0a3414485d83b0a18b0a3c37a50518e4a2ffc25890b3088210fc83b90c50886112c0e0905120ce28ac3ae8014a18b103420780150c721d9c29d50c387823da2860ca1d1876287a85fc6c508cd24de0e08936a17b1efc3db83250646311a859c3b1216642ee7b483c1096142e64af8598a16f301423250b58c6a317a859cb47076142c60de8c3e969b15ec5a650af86fa299a856c7b71a360c6c04747ed8032138c3f650a983821efc31988eb002a0b7c35e50a78c66004a852c7b306320c6c62350a393b628040bd89b8a1431cc44795095871a424a835c38f2125416629c80149df70c5483544b18762142c74484b10f7618d42cb84b31df512c625883b10a163a2482c81c10baa18cc8528415002a30fc3e1846b1542119a82cc4b10762142c7448efb0966165c6dd85990f6206f483384149df7142c2368d490c2215ec74c47e5a0de1f1c81f44b188960f8425883b10fca183c82c8efa9fdf3a2481e86bf1fc63e2c4794f9184861af27bbc49b13c227948488f249df70ec43f2850b1d1218442bd84b11d3236ec2cc8beb037a026420a4e998b32319c2f344b18c6a12c225acbb9002a004c00884b489630ec4258801908821fb2258c7e507623da4307850b0896119c25184b108063ddc2f484011d32119432c8c050eea1b0c3dc85df1df53a663ff87671d313dde49b8beb00221fb249bc09703722fac2f347e58762142c52b83b10a163e445a390771a162d741f0844b0fca41641d88b4716ba00643f6c4170bcd1fae83787c68fcb006420b85e90bce07043f287ed0fd618e447580150d7a0b4c60287a308cb41bc3e38a72882f063c0dc8172876342847f785d1126e0ec47bb909f082e11941f0909508be428a84ac5d107c235248538539002a4252850c63507613dde7f785d1126e105c23282df080e419c85090a70f62352425984a31eee161475a8aa0876324dc1d885e09fdf24dc20b83e116ba177485387ed16563fba853c6f307721792850c2df1456)))) (q (q (ReplayFast.packedGroup 6 0x42d431b88b505de0d7463f90d686bb188422590d70f863ddc08987b706ba0d940288fef20ee0adc136446b8016142c7d643b18516110c00585d5201a22d2145c00b0762032c285846b0a16175c7a48b4d1ed20a2c45c8ece85170c8c14583bc91730c9462348b58c6618dc00a47e18a721dfa3cdc5ff13950ece6a38d251bde26aa005c00b08820ecc2ee47818b5a27a2376c7b91f5d0ece00583b308822bcc2f280190c351a863e08af08d3b26e410589a487670f1431a83b2876b1ee44a343b3801611042218193076611042f283b5088620b22edc2d511e50ece2258b671f5a11841d942e1847e0b821d9c62120e5087629585390f45064e5798f61201a0052005c00b043a032c1d8844b0d42176c1d981930dda3e342f28af30122024c1db86f30f021f843e990f68327112c7f384ff1f56176c0c9869d220d0ece1d880cb00161a842ed8621076642fc27f8f8d0bca0edc37987310eb644321d9c3b10196002c35085db043a44241d945db92d6176c40343b387661ec43da86ed1f1a232c01f803d116a0dd41058ed7121d1bb63da85db0dd90ece2258fe709fe0ecc7f385db0c422c9c1de828f223511a65178c9516f50ece34e846883273f9c2ed88071ec218841d983bd051e0a5403b819311721e6c84f48b9917200745fb88d287670c941d9809116412c9e19283b311a62c9c3784fe78bca0edc37a4807864644423cdc1bf01991a7631d832502e23c9c84f4469919622e440388b484d7010401e859e801709ac34e80cb07621a846e285e515e6423c7f386c508d2002c1db87950f36429c11c82e09fcf1a84310821d20b244242258fe7180a1f646e18685041626a43a289aaa11f09ac847905901961a846e285e515e6188410e869d0762112c1db82fd16ce18cc009823921a52d9e50c8b67143d423e884821d0896423a350c0cb07821a82847cc0520aa432c342426b843a4164065844b216e425a0fdc23b06da09ac0fd50598d3a032c1d8908f02de435482c86c51a9228e40098769052208e417982e0a0b3087482c86caa18f1da43ff90c6a1ab087487850978896445c3505073a1f21f6267bc30119251a862ee85e109fe05a403b469d843a032c84b86211b8a3e3445c88cf0c6a315c469421d81960ec410e8cf7001e1a8434e8323052e004c481c16f07791a8635f86c121a91a7610e86a10cda032c839910f0c42240c336869d079a1bbc1e784ff00ed443e06583cd1f6d41ce10e86a1019619b483986c31a9243347c686ef0c42443a839c21d0d42032c336910908961b3425991150c42448434e90730de213fc5ae828f1c8a01da890c6211207240c19287b6a22b29ac88a42b1877a0ac488dc3c300ed240e00e88d312061f62839cf8d221e1bba350c3b10f721dac65c421d81961a8435f90cd1a922bcc88486c11f1a446c2338075043a41ca88fc9bf13563b8c4e8511d945e20c288dc44b0ef11a86065844b078a1a8288cc5350a721af288bc3cd0d4141ce31983230ce241cc12380128ef3232c45a8779119d432e86589aea22b232c47f801d116a1c246f74e9f935e270c74f8a16a227286c39a8a1ea1fb43f44fe5111852e0ef2887c731221b1f6446943c988c60f22885c5ff13f544261df80caa20f0244049808f21ed44165fe880ea0e741cc00951038dde40343c048e78122024c04788e6a203092c1b650ff812e4212614d00d1ec230a284ed09d0b3543f62ff8a1aa1f717fc5084d5b8f82356c3db50f9a0a21d14879ca111aca27e2828d051142d432646d8c3f06d534ce69990c913c143b64f1817b138143ae4f0817b137d438e063803ca19f27942ff89daa1932f344f150c181e616127b0c4e11ec13676184837d1b3939b673687d8a17700f401f801ea1530ad41ef508b8bc2422c2cc508f8bc2179431c8beaa0f7068c0af50578f1e0aa43c54fe1875a0ea41648282989f1d6c3fa4c3b97d6439431c87f4968f1a14340870d12ef3f8410749438aee06142b9469b922e25dc4a140cb8d364324065809715e62fac251c4db14ad032e627869b019630ec36384b309462d1c2318a5699e3030401e4b47a1922d745a385dc9877313c0658c3b21761b3425984a319e1313e34d90c9219e1884065844b189e18d482b4c4f8d364324867862101960ec422590a9211e43b4814818d0966313c36686e920f641a2847d0a90d36032c22584690d860f5484750a98d36432431a90cea01b1bbc16c86f49a5f0dec1c289888d37403431b80cb0d3642a485d86c7201a43cc6974e6d9abe1cec4e98c5513c5357e4ef8c55139d34be85d863311ce12cc2518b4708c618842258d2f0b0a3da42ea82891abe1bd439886590fb24302697c63311ce438c6978e6c91cf00444734e6d8c420a2437887310fb239b486048e79772255c00988e71fe1438e0c980769a5f1ec433a90ea968f2d1c2358b5d00e601d42f28c671a5e005c8718e3ca1ef00445dc8957002600743848d82a01b032c34d90a9217643cc3638bff08c6128c259900d0bd236ec3e590f6842308440fd50f79436284450f90d1158540362ee84e10b0a42ac80690f5812a1e02879c0cb0d3642a485d90f1a0b21b1a877c16d011d3e8617b821103e63e82809c3212025438663d8a10a1771b0c67b866d1876352423390cd0dde395c039876f037642ca65bc7b9196d42a634d80cb0d9a) (q (ReplayFast.packedGroup 6 0x28f44d785b50c5618a44aa892111ca361c5fe8a2d192a2944682829f00ed36ee1a687ae947b002c32d86cb127604ac3108ab5224a44a47d68dd10fae1a3c5f8846f147a397c6c390651b762572832c5210356021c440912f07e1374632d9125156a1f6c832849b20c6448c4da8e5f192a18ac6e850658fb61cc432d862120ca17a47b48e030f96288c31089990b6a0e1c8848587147a03bc87b50658bc2111c864858919c6419251ec6211b762752095c6cb025628f43928a1113f2240449e8971091a1e1487d85a5192a2ddc3ec87dd089e1c4c38a82d1224128f63928a3c9c9f004472745178a2e1a3a51ec12b0d9612343c28a3d11ca24844aa89a5135e169464a8d8716ee2ff458d8715224128f60959117025624ec3658a3d226227fa899cd871cbe325458d8d950fb944c632d905522621c6c26d855718461442898c93511f21f643a78d871cbe1f748978fad13b544be64a8d94a25b228c2a74a3d8cb604ac49d86cb091a1e143ec874f0ea24154892912d09d21c6c26d85570a2217a42d286510c9a3d7451e512d9aca2a4c7d69062a22f3614887c5a512d104ae392812b21e53afe87d87ca9c2b38543ed82c3059a096a095c12b166f26946b289ae8257188449d86cb02560df41c384a51aca275466d8998894b18844e58cdb131d09862a78656825744a432d9125156a1b3c2468785221e25f44ff86290c56169459b8a2d145e312c02e8061124e08241548819154e1a14130825b222e114c024821f0452380475f84a513aa270c06987c3062a0e2c2ba83710c8e03fc095510fa25a397c6c391290cb6449455a84698c5218ac2344b37a252196c8928ab50c5218ac8878b37189544b605280a112d216942ff8656a2571f1c2f48fb6a253089c3a88c7aa24f13ec3404d878e26361c6c15125807200dc34a512392b20e0c72c505194823eda74bc4db0a212cde553911692771b2c3c28c0512762cdc4d58e9720a2296c50b8a0d0fb21d4458d8905128225d42468e5f20aa288c4ca85b1192a44847d3c6031f4d44860318a51114e28b42a7905b9eba195282ac44b17f6002a828c72520a13a5e59b8a0d127630143658725142e18844d58e9720aa0df41c389d11b7e265282ac621135641544d585b5221227443e1905b0b02446e3068a92a21308a434a835908de03fc2cc50558fae2fc482a89d09d2f188474b837d070e274466d89949d2f27ec5fe8e5f120a25044ba878522122bd4315910f010e080c11188751d2d442672f9108a22f001c11184770d29445622c87130d0144264fd8905128225d43eb9108966f2cdc58e8725142144460058e6ea21f18ac06b50f98a3a068259bc6cb166e1c9458e89ae966f301424687251546390455a874518f61f6487c81ab0a4208a41138037010e312c4408aa707e2441c59b87aea20f148421e8476a1f32c744be4b3786220e8459b843b14f53afe1c18a2f116e1c5c02e8851060e129249dc72512752f7e3ec8b3b9c8214845cf8b6110c22a8c0d582cd1d7e021c5168dff01c2220403683f11c022f7a49dc93b129225f45088a17135e41fc4e187d918f6089c1148b3b1c8124ee60286cb1276441c50689bf135643e488f510d911a116a443c88708b543e6105838311aa3bfc3898715120a25044ba848d0f0a41543a78c951ba220a403188251eba18ac43a88a7103a0bac2a782610caa16c402450558fb243e43474b3b954614840d58b3b10fd24ee602910712ea25044828a0d137e26ac4fd83831dfe082c38a871320aa24ec45cc8d508a616942ff8c9514be20a4412886b101a0a1445c51098fb21a3c6f987db0a4206ac06b4dd18e9e3742883d1071352421c4de51078e8a1f643108c74a1f311bc3108dbb8b6a36ea63acb6f18ea2a0287bc47b00813fce7f9898f0b6627a2878cfeb06dd435e1c38994a1ab27642d489daa1a7277c3a289e0a19303bc2c450bf942a368c3c550b793c628dc4e950a7945e247a304c6090c0e2dea511c5bb1445042e085803c8953167c254859aa13f1aec2c44e839e923da47415097936e0dec4e4508f93720dec4e5507784520df41ab500f811e02441c590c89a8f03dc6a341a98352403a83ac303074d41ce24d89dea0b30e0c1c38986a01f067c0974fef93420df44e34fe7893626d27d7c50f0bb93d964f98ba914353d8e25887da9ec31f2450f4f499ed217826dac9f30bfe27a26d4cc3f20e9358e31c8db49a8f3da42c44c7f942e29c450d4c758bd2076a612c17114d63b3c2f38f69032e140430f4bff8b1236a42c04b6788f611225aec31d1ec52d363af8c249653258c2cf409b802a30fc04d4b2789c23d92590c3f5201d2bc64d783871331251e517886f05d5080610088b9860a088c0f3478189ba00522edc07518e911ae2d28780851700540b785e681971efc569400b81962d74005850b0516176c30a846d09663a242358e988bb7032c1458bfe8197002c308857b0516142c74480cb08823eb474c45d58b5a27ba065c00b0a163eb4065443f80822ca21d8c54d13e50bbe4d689e31382358c4cb428b876218d400582ef14820a2c45a83cd0baa110c21f844b216e1efc85b862120d234cc3ec873115e1175e16c85da8bab1c94177c00b0a160bbc1aec1970c3d0bbe1d8800b0bd2112c30787e508d6002c3078f690af60a2c22f83b1088610fc310850b0896) (ReplayFast.packedGroup 6 0x4940938125051201ac092812b180a2c6c6c38ab5224a1f643ee874521a625d445e412b824a01ac09586c5024e0844144cb1d1419084609387d90fba2c6c39887450ea20f844ba8941120a27bc2ea8e61106228bc0cc83ef1eba274432a831d0f860e443bd853d16a202b410f823f007e2c4446d8781116a29a2093d07f0fb102b618f80ac824b2a7c03587d90fba0b4447a8877025616b46c28cd1042224f44808a1113be33e464a8e611b5e2c0c6bd851b0a462c047338499024e0494225828918b626f2108cd850fba0f8432d8ab5224a2c6c82a82890422270c4f290d106060e446a08999070a3a044288d9508aa151c7a2868084232c6c32d9125156a36143ec87dd05a20f8412a8d87117a26d47308831042220fc1f78f5d138e19541c88d4113160e1424a42898b120a2486e4cd19ed21c740058cd118462842668cf690e3a1f643988e030c221f741f0865b1196308c86888ff07221dea628c7c31ead309627188cb02d218442f24a9f90ee01ac3ec87311f5a1c6c26d8e57076e1bca47ac06b02561b144f98a9f0d8a27644f68965126223d47308b1b0fba3e9c8974a9f82561b144f989ed00d61e146c38e61192a23d44b28b7b12622c6c3ec87dd0ea20f8451783ef13920c741c891211ca6344a521c5230a3631c24a1cdd90f5e22de197857690ef1b3c035812b0d8a1e1445b8943129225f450889f313fe31444f2865b16362a6415587dd1cd221dc54f87169287250c75f89f8928722dc035812b0d8a196c58d846b1b0e2ad489287dd1b0a35944ed88bd9cc244ba45bc12b0d8a250c4f989ff0b523144508865b15320aac4be8949121a1b3c035878516361f643a88a9f0e2e22dc45e8a2f10523d7472349438256359414348bb88ae290a445c5790ae60384445406b80d6301409586c504aa16fc45d894912fa284450b89f320fe2e7c7208aa3059a14844bf84710356312c4328867155e13bc0ef823107ce3b3438182a30d0522ee0358b1d12ea25044828a0d08d3361c5fe8e6108d1062e6b28cd081af024c273406b80d62a5438e86f90c4204ac36280d71ed23d242ee818b02cf35242c440d78f923142035c06b0016035c367862102561b1412a878503f6059c4868949142227cc4ff89e50cb62a6462882ab12860ca4181820511761ebc6ec84fb116e1c5a4a1c9ff13e6284432d8a990b523144155845713ca25f44a4890d0d9e1e146128d711286373a612c7ad1dd2075c0ec8c7b0fae0e9a0fdcf691e92177426d909e82cf035c03581fb0c421f2c2f48167032e054c0cc8629192a17fc30189f9126a25a447c8bfd1cc5059e2f085dd02ce3ed260bc6210f2b1774144c4db1525054e33a8b2702a6004a0fdc01b0ce63f6a0a9c75f21cd01ae038829f0016035c310812b0d8a01ac3ca8a1113e6279432d86290c56232c14489c3060607ec47f80af182e046419087c30b36167c4b1848b0eba3cfc2be81530199305e4f283030b5a25f44a4890d13aa434451b837b06a635e43a88e810d1a28cc516844d14a2151c24c415393ca054c2ec8c670de6320413c83af07c23e7c86841fb8cea0a347018b270e621d7c3ed8bb907c2434480987c303f5232e33984e30892305c64047958c42035c035800b0256308c2f0828905f2030c2c442f98bc2111c17c807100ea002c0b98ce3037206bc3ca842f073a38842c4428980ea2a4a108c8f1125a258446589de80d701c406b862102561b142ed806b13ca17842ee815318ce258c2cf87c319362752035c12b0d8a176c2238071042201ac2f085dd18ce05b44b18f8f05122a3a108c675051a380c59387310ebe004c3e590cf146e1e6c809823b042101ae047806a85130a2437887b10b3d22ee4868949142227cc4ff89c30cb616a422b8a990ae608142b0855f101a376437188bb103215e438b80df1849419602384a081af188409586c501ae1be438e88e518a21be48954c51942227cc62889fea0bf136c4b540d781ae18847dbc3c111c9320e3158b4d9b0e232e64a910481af43cc09586c50c42320c1df80d71f6d065e2ff891881af196c8928ab50c422d3482f8297032e187c26d85e702e2232c48c88cd113e23fc314862b15322ff4730820501ad417e31081970c3e136c37986f50eba1d7c3d885e702de026a5a6c67309c62c9c5a6828a9b9305a42f34c8380ea3eb2612c04709ea12825e2c171064a309457383bd0c6e0a540084b678cea0c8c641493b864a3092453c06314a2229c516854f178923967b48fb68d7719cc2718b6682571b2c49d812b0d76183c38c91108d771b2c49d812b0d761c7454a88e5093637241e189de9b931b2c472849b0df2196c1e189b51dfe2682472cf691a8e03dc82f46bb8d9624ec0958a3d20ca1e14365893b025628f435d800b1b9226bc472849b1ba22682472c955124223942468a23130a16c464a8d8717fa2c6c890829f1a8e01da6e4c6cb127604ac51e86bb1526372288bc9b521d31f0c7ac4dc989361e1424691231ba242444da9063070644a432d9125156a361c72f90e9192a047c4148dc9104944262d88950a1d3397c6c38b1b2266262c2d88c952241372643a881d0092372235dc6cb127604ac51e86bb20cb374487489de9ba33eb451ec71b09b6155c231860d0a211aee49d812b0c4228f438e8f691e921aec32d90550b1128f600586cb0256))) (q (q (ReplayFast.packedGroup 6 0x188473a4b9189622e4437d8ab10f16131c29e851114ad2e4664f912509622ad44ca89fb070a0b1c06f806d0962399473a8f631e3a191431582cd20ae38c2552ce6f14d312c45ef89fc910f270459d89be825701ac25384b1180a022c68e83510d8e123436485e90c1e184c0958a0f17222832095c4b104aa3eac79f812b058e24d44b489fb13b61bec181885b154a2b0c3c58425086e39a42788886825725644928b150256327a163cab51cca449458a8c9f14d226542d286fb10b62a1c62b8aa314be2e1422982c71e292f7e4bc8909128a265c50a838517bd29a61c280df16d601b47008e751122441a234c993070a240449e89710bd2183c52089f9053e11a406f8b6b00da15e47008dd908b2206c5bd804b039604c2095c12b0fb1129e534800b01160d4403586c70d76295c26d8e971852179425384b70f621ed42ce90df12bd3cfe4e0899713fa278c774c3850cf1186e2f084a9018e186a766cc070ab614b43774a69894a0d42095c521136a18ac72e8a37025629a275fc5a5131d399e2d88986994726d41c2898a8d470b540f88252811701ac36486c706a2022c3518a0d0962283c5c8c4a516772ac45e684c717211a8e2dc839d009a12941e28a5707b2136c2f290dd18ce0532252c61314ad022e3518b3b00d61b243638351009a047c2dc808b078a2c5473a846f0c42422a045c73b0cb609542f4860f0c26290414f84a50b4a39948928c9f011614f42ad878f0c9a144c1608ca2894b1cec14389fb13b6315c51b84a48d4701ac36385b900d61b1c1a883c514ae0f64032861309b6002c28884a70aa2440c3d886a29c8f05c40494b3b80d61b1c2dc806b0d921b1c1a88d1d1c8e28544e0865b167627f430790550b012cee4a2890912f2196c62b8621167636f41bd89d29c8f0e741e28a5700ca184c26d800b0a2212dc3e990dd085a2cca701c5bb0b0137962dc8b32856b0adc15a826c9ba310cc1508b7a8117196c39d9055011534761ea835083b7076c5584cd18ab612f262dc21700ed0d461a8806b17ad309615988e497af2874473ccb1143d0d4603586c70d92239c1a848118b622662234c5b113250d46408846917ae12345a3865b0e763af44cc89c30c5218ac1c285b118f62c544be894904aa1f6c166835118962074553804b08ee441c09684330f5e2a7e197868491cf01ac36486c7102211a45eb85b9091a18846de88e7129225f450889c313aa196c39d86290c560c0463d822f18962a9c58a91070f5d239e75e89cf0c5218ac61086030c0a39843f48b0288d3283c50d8469141e196c50d8945121225e46c390551cc232543ec8f0f0fba2c6c6ca87310d760f8447389e288d32514484897908d120464088a9f17af32c45e2cbf714212a7e24689791212251450d8a0f153e265c2d88d87192a39845fe8b1b114d2a7e507865b20aa359480b89fc9023123454f8bc510222d1e6588a1090230e5c194848d04aa196c39d8ebd121a25244be89990c5218ac82a8df1162a327c10f881113aa28dc5a389e513fe16d41e38f690b01204618a8810968f196c665822f1c62312c02e8aa7168e114c23b4bc592f224244a28a1b141e265c314862b0b62361c7308bfd145e228c5bd854f0c0a1e4a54fc04d174621dc32d85b90c422a7c82a8b1518622f5a5d1d0172046302254fca0f0cb6286c82a90171aca20fa1a8c3e1043e03fc1a8801f13a908e611c900294d31f6c3d782cd03c23dea473cb67178a239a45ac6030f8d21de5078a1113f243ec610483f93fa3af44ff406b8e4a01aa0fdc60f1cdd01ae0fd862100d6284c32d89111302287c43b86c513ea16b482a8d65140220fc4f38c95116a271418187cb1cc22c743d785e91062211c42e89c50b7e18cc31b8ff1057a29a41bb906d070a0ff46a0899a94d30c0c54d8335040a3a5405a8fe120f641d245ac65b2236316c2c480f7152a22d241fca13143e359450083bf138a0e7c4fa8a1f0cb616b47848621122226042df86330c6e3fc415e83f714d234d450c904d1cc21a0c2268831040a217444c883e94d330943af8bc516ce234a51ec0b501c922d62c490c90c6e03dc45a487780d6287c509865b0d9621dc4f38a691746232a43bc6cb00d626c450f8a130cb621dc1df8dd12095232e82a8e6e90ef0e7c0358a13140217fc1df89c5070621da45ac8cb02a6234a0fdc72503f50be6180851a83f701ac509865b143e22d454f8a3d20aa33443e487cb0df234d42f481fb1f2e0be2668c06b1426196c82a8a9f143e2c7450c83d103f528f60358a9f116a279c365849b19a228f45494cd1943e316e69a87c8981316ec7bf4ba3a236126a5ccc0ef171316d42c34a9f80d6287c534cd651401088e1118df31622148c23b48bb9bb22e2452548b988de2c4245ac06b1426196c1df89c5116a22e482586c50bba131c45d48f5870a266a45dc9f5143e28645b08d35073e196c4888981209a1154341820518ea325437087491a3922e653584471f5a234c38d905e916b17a403587cb143d21de5b7865b222a16944e2894d1222260473088bb13ea1b144d88c09041622e241fc2810dbe1b843a384ce8a8f183c5d187d314ba2e640c690268a3737943d74499872e085c136449590364192035c72500d50a263e18391042302b43bd90ba825720dc44b9106824f1a1427c8716824b183c2c0406b80d6) (ReplayFast.packedGroup 6 0x3e3e398878e83d740340f586f49ef7143c28387a69eb71bec4df4c1198223d5e00c861b0bcd3d5643882e89e9743b450e4f4985b6094a7a2ca1b0e76287a7a0c09721e93cfe287872e9e2b023c049809114b13346020809319a1349e0098d269dbf115c4fa4e4d862a3fac7264edb9db6166a128c25113b53b6e2cb896316893b166e189c49d6f27ec3a28a009d2f0c246b54e758c1e0dca733c7bb18ba1fcc25c8bbc968b177475b85e691eb111c87785e0894f0384253461b8a66139a15ac60f0f31076e52086c703b601ac15a8a410d8e01ac5a287bb11ea186a5a2c1db00d62d143e68350968b076c03587fd168932e63de84110ff123d63dd88f51971137604b801909ba05cc2f342b58ffa0ad2722c117187d2d0e3fe8b429c6313dc8934d318cb626f25a0c097012a1df2546c0c71682179c3efc5010bc112e629b8ec4895b198c69844a989c20aca232c7bd08021fe215ac7bb056a1fca0edc06b0f76076c52086c700d61fcc3f782b585be23d42548a7f1d8a30fa0d9c1b3037a053a0edc2b514821b2412a85bf095a301483781db143628444f28a1713fe1ccc252903f10c21b7436f878b0f1a14540d0827b058f0b1c17441db948212b415a84b900d61eec232873120de1f1c2f490fd03b62ca2256ca41056a12e4363806b095a1cc43b987df151a28445dc865b0d1e38c42378eb909b60d72546ca410d8e12e415a806b095a1dcc3ef8c23088e2a34718c5e1036e12a2546c01100262a340cb87c6951b00440098ede895b12e403584ad1bba2e42256ca41097201ac3dd84658d9212b403542b594820ad460286c71c62286c5088a170e66076c50b8a1b20de15a424685bf0bd2119436e878b1be214541528a8d034138c652082b520f912b625687f8856b12e452086c70d920ad40354ddd880610145dc4dd1a1561e62256c403080a108c20f80150022255c46d80130076007432d9089205d0ad63dd85b5095242d42568dd119721cc43b98c3f036e17847a485e9084e0ad410f87cb21c1374620188f5187d12e65208dd120de026404b86c70d9201ac3dd84a908fe3ae42cb85330b7212e43fc84230802107c769895f002e178412985e904da1f1c0fe90449b971eec6e54dd1948201ac2708dd11bba3ebc39785db1475377652084e100d61dc404c86c70dde1bcc3d886750532179c0388c6709513746270806b0ee228ec7b482b30f62351e20e87f89a3b1da420187f4984b103c49d808e831306bc0c490b297c714042f34bdf8bc216240dc9084976f13846124b27952a2c9a5c8c7bb1971290603587ff148129a63de8f4a948318d45348a40967716244958347042a3da21a7c695069e1eba594d10b142d2a963de8f5494d31eec1a884a91ac63d6c3b490b094b342cc00a8bb6948318d43dd83511ac63d6c3b488f5013525fe20887f091eb18d40de81b90bce1eec2548b2891970e74217489b881a2d9c04848878f7a2f8a3ccc7990bc1207e4da8ed7138d1e668428588832719cc27181928e4307dc3db442580e2351a1a8c63518b904ae202863b0fe903e6086803c81170f1419a830313cd01ae035808b143a284c1a886c904aa1b1c0958a19084a28043078d1d0e42325c3cc885b089616241d580f91db6179400c8ddc8f3316ec2c0844b20d11c860458d1d138a0d4403586c904aa284c09584251402183c363800b078a16042c485bb019e23d48294425943a286439986fb129a24444c085a517961294834878d149a114c15382e903ae21bc4388a4b10ae37a452f820e8257022c509865b00d625344c083510d8e34744e2812b0df21c7c0bc8615084a232c50044258cb61092252c73f18f60b043c6412b86a2002c252860f0b120f1409544a5811634744e28351140212944cd80df070a0f1482944b78e161c845bd44a59a3a0d4403586c70d922d0c252839d009a002c52b80731d2e10b425b8a588e4301b419b8dd90cfe15da253c0d911bd11a6385888a884b036c1838f40858f226c43a40db8cb6036a095ca5709b6437206dca9711be1a02045c06b0b7e04ac37c80db127a283c0458c0509622834340878b0f1a2ac45e687db09e22aec72d81a110ce242a045c35101b601ac09586c90d8e123468e808b084a26f44c982c713f21c7c2da8e44858f3ba43cc89de81b701ac36486c7091a0d4468e808b0256109437c82550b7e11a42588887094e0b1c2b487211676017c4ca8d83162a0e140e580db0b6210cc098845b0096207c44642c78962196c390805d0f160b1c300864518ae27ea253c4b1110e196c5348aa5205212cc1d5858488d301ac36486c7091a0d4468e812b0df2095438f817908d2129c390c73b156a2a5c6c18e650f1639e458a820d0a8a3742253c06b0d8e1b2412a83511a3a022c09586f90e3e05e4234865b091a109482a8d831cde1be44cb8683070a25144bc871f02f227f475788de88d3196c4e08e2f12b223a4341878d1be2327c1538b8512ed109637c82550b7e17a43078a41053e1c8460282c708d226f2163c4b1094e29a4163898f126a25a447c89fb050e0e144ed885b084a2b0c7348e791d022942253c4b1138225644df8e6713721b8c4308ab10f1a2c547878aa31e3a068472d886712fd04ae0458d1d06a201ac363800b094e3014258812b1722283c59d8a0c972312c42468887154a2e442c483ab0bc2)) (q (ReplayFast.packedGroup 6 0xc546e68d15215a023c375816d0bcd18e6177863503120f1c472457b8ee21384544863885df2f7c31a8189048e323c53687bb1db616dc17787310ee2026c5a3857b1a41358e22385e1091606dc55e457b8312091c3dd86351db616dc2bd8c231d0934860cc89c3121a25f44a489f3143627944cc83851d0232ee2a690571e66196c63d8df10d1e0b045bd8473145d0bbe1238c8f0f7618d476d85b700a2168453681db17be06242328b9118ba1014211841f013628ec57384e10bd2105c75c801708de094c13a82ef184234825a3cb47141d29b631a8a6c991f18d47db818897bf06243b9840317210ad630782b5088e4332529c7fd1a850eb683d83ac86a3294c3de8ef8855b1bcc15687a0831318d41238bdf0bd2183c3dd818920de1f1c50889f3142e381c50d41899a3a1ffc3f98d63080a026a0a2c7ff0a8e17843fa876703121e642c4858102c60eac0a2835097bf2f7c12386350bba258c2f087bb20a6167c2db81b7187e257c299846497bf091c31a85dd12c6178404c809517d6100c3dd90530b3e16dc5c887f312be2de43cc8bb7863a323a536c7fd1ce90d46854842e848f091c31a8cb706a21fb48668bde86a31dac3368635226a2edc5368698848f091c3b087ff06a11e064e18eff135d091e123860f20de1e042f4914a848f1e0412386350f7217742f08d490f323d1c0db8f7515a6166c24380410b6e186c03a87b706323a0a3c0c635229d091e3c086350f7232ec3ba8be31eea430c3dc85e1224e05bc1234cbb8c6a1ee45b847818f0217a4307906f22962e4420e83508f0318d43dc85dd0bc235243c091450d3e32ec6e851458c6a45123c0c6350bc217743dc913514d605bc3c0826b00261dd45b84bdf996e2f7c48bc76b0f7232dc3368f69095245242028916a29f1ee43f7c7f9083a1fba8a6c66f0ce2023a8a5c7310f8e3d928a4c4031bf9451e50d8ab1142d45163dc8bdf0ff1450e3ff86ec8a8f1fec2a35141968a139c667807318cd391e12086b68af743342bd84468c7318e43b884e1176e179c3398e46a27f004400a803aa27b006400d83271a2944ee86e8584a27318e458546ed88061bb2785c76f1e1503ee07d892aa26f1dbc37b42478ce20c8c00990710eee091a89ac40d1bf944ce04a808f064a0a6a5a9cb53002544c629a85390d650a6e14d83bca25f280450e8a1917aa27d2621c8a10341240e48189fc8e3b0a3c38e86f097c705c45358be3188529fe88888eb14fe1ad2895c735156100fe01f80410d71449e2ee85e102de44442228040a2430054009826a9eeb19bc338826a9d6711f475949038e6a27ea123c6b5048e07c44818f74a2231ae45bc86b2a2171ad429b86b8a20314bc25d50fda1e6266287dc6630dbd0ae615c821aa1f3277c4f389e31d7a279287ac05104ed43ce4c98ebd132d412e4eb904b139d3cfe79f816f1276201c0474f3f812a025c79f50e787f61fca69fc9bd138a34fc4e14f8d85ea0ff47c6472f80e601c439750e185ba1bda75bceb713f1203e482894112ea203a85ac097012a023c14585011f5942c6179823f04e942ae508865b1531427e3da8374a133185452e508b8dfe26fa844c11b187d419617982749b6f0c8c6db50558b2e166c82a847f20c9419e26184c10a0a156a832c95f199f179c66785e097d30c742038be8a0bf274437d89d2a0ab165c2cd844512be179a829c59712c61772596c11316594136286846c9f1b10bc0e9c19103a518ee44d801320e218ea41fc83f13f13c9e2ab87a69d9f0b5413748d39f1a234a529c8db002a30fc77c8b5d14a50a6e767829a9bef072c3284bdd97ba37da612c40f0c75226e44d832502e23c9a31dc16f100e025431d8c251e7f138c145489b8ee60a5444d867309c61bda51cc6391ebe13843b88a390bce176c79f83b90de537263ee87d907c21cc45b34b2789c23724593504ba132275241fc83f140139467288c9aa0672ac443084cea00f0e548034c538f4a314c3cf4bd388062f4a814c011002a40a2816c73317412336008801500262332814c0131231409e39989faa01f297c06d4b198aae2c62454c0e111513c7e6b88f851e3e29427c2c70d041a2a5a410c74d10411f8e3df87e29aab10446aa4e238b663e1234cc7bf0d312db63dd8b6c97831f045e04bdb8f762f6a0f7c32103dd298e3b583510cda003453187bb0fde18fc48b82d70dee419c28188eb1c461af225bc70d096d09662928258914f36144534cc78b66331a650ced11941334601d8cd09e1b1ef47864e4d871639324a3c0a3128d35563bb8d548bbf19c42ef4fd18f863f4234ccc3f0d313ffe3de8ffe96db18f45b6402d865200b2115c66704553f7e049900e8d5b1ab47ef4d1188fe3442811c66320653ace00d8eb29d7318d475c456b8f7215aa653c24b194d226e3b9889a89330bdc24c50038f824402100c66704011fb63f684469e5f1ee47974bc18ce22f02165c7bb05953ff61c8902c974b1ef45d24eed8f863ff26d5c7c31b5537f63dc8dfc83df1f0c0f74aa98f7e2aa269cc24b1a71324633a8c909a3b1ffc68e44eb89d643e270bc0991c2d068627581a0973b1ee4776444188822e7279ec2bb1e793f6e5288b7b145a08ac5254b95873a2e52115c73f04561a42574c749045e2ba27dac0b31fc13ebe60287ae9f571e9c67f85589f2f09dc13982f104a5) (ReplayFast.packedGroup 6 0x1b82169c671047a442a0f7c01905a506462d289da81af18d41a086351a3a18d404c835f03221eec04a9149064e1cc45de8b7901ae07bc63b84c70dd5035e0c886350f760c9c39880d70322002c31a87bb064e1cc48a485bf0132103404a8215180a0dcc3478a8d08de2af2206c8f912d227e44ff89fb0dfa247c3e384ad0f1629c444c86030876145426741918c6a06445a1840c896b168c4db44ab93b6168c4ec419198660642206c35f0c6a2e741efc7fd1ccd0f1e5ea89d886bf10341af876917210d7e2068095013218d43dd8b910fe62de45db840d11360f145c887310c6a0d7c06bc0d714350d7e1e28635081a002c44d835f0f762e4404a8731127644d41b9cc0520de1a3c3c5846f0a9a3b4c7b28db50fd50d7e2068635078a002c89a889b13f22e443b4821485a711ec7694215941e28447c98a0c83231da452087fb03220b4c3cf909906e507ce6038fd483231da43fd87f4831310bc7d68a93057606441ef41738f7a25fa0b1c9fb163a27fa095c6c31c8d002e005812b0eb6062421281630c223da454a87ff02e5058e095863500161d6c0b184e714762a3c00984471b5105ce17d879e828b04bc4a8412b831204ac15083c7031204ac0a2860d0c2218d4005842509561ef40b987690c7505ce18a87bd0c1a1844005818919721fe42098a5902e62f740778f810c360d7c59d41738c2213742aa8a230c1a3da463b81731e2a07cc2bd8215097e15f484a804e895706240958a23095505160c486350bba1fb45ff412b8c6a062400584250a8e04ac2318d1d0ffe051425a85dd0bce18447b482fb167e42cc49b8c48896b1ffc8728beb0aaa2cfc3ce82fb0e59051600587ff1a3a112c2a383fb0fea30ec3b385e702de12d2095c6350312002c21284e70ba21ffc0958767028a18443068a59080a31220a2c00b0bc205140dc87988257002c3ff818902561e643088f690c1a0bec59f8a588d3715543d0463b8ece29642da8b728c37090c7c044ab8c6a12aa2ecc1f30bcd174631a8189218623d22bdc5552201139e00586351a3912ae0c487bb0b6a4152212c6bf14810bce3b086bf0d6d09163de8411048a0c7c1ba42e1872a0134858413592b239644aa411785e60b82005c635026a002c0c487bb1b9616d42cd81170bb2004209ac00b0c6a04d42bd84aa826b062409a86350ba229b427385b518be2fcc23787310849139e31a8189026a117c005861b0f7616d421f859b09ce047230dc635031204d422f800b0b761eec21f80130bb31dcc19345d18312118c22f800b0f72245c65b866d0ed628ec2e88a7f1d121a6a1e4c6f91b0504d60c48135173204d431a800b03121eec2da86bb1a3610fa0edcb13142104d631a83c9031204d43dd8dcb0b6a39142cd4135831204d40ed44e78f7a3732212cb13168d04d631a8bff0792002c48b860f0c1a06242dd84250956156c09a44ab812e138463b4425801606242bd863b184a29ba1e4c00b06831dcc3dd832788061fe20edc5b5201504d60ed81890b76161c2628135187105b66978b9b130d002e0b6800b03120a862318a9282db1eec0b68bff0c1a17a45ef83c90c6a1fbc3988b4118220c9c63b416d97be0f240058425031218d43dc9149054217a4306914f0e621dd452c816d064f131c20b416d8bce05b48a682ef0f6e0c6478a42a18f720f24005863521921e642c4914d06821eda06bcc751429002e06b844b05421c7415080d70896420c31a85dd01ae2fac29782a121ca1c9c005844b0f721acc32c90808543062461e80d683e714bc2228cce81af035c1508c7e81af18d40f985e718fe1ee4306832701ae3d5c3f743278036139c30d852f0bbd035e31a81f30bce131c3dc83c918fe183c30685e901ae19bc3db832708ca1cc420bd06f0f8e451a0f9c63522921ee40f9816d00221dd46a38b0a83e731fc2ec81890c6a1ee41e4860f1ed217a463b914d082e1edc17787f320260c9c0f681f30d921b0c17b8fa10d722e54255900a8d9341bc3644c7f831218d447a4a47873a291a47ace031d090f2647a83c70792062261ec46308be18d430785dd1b96139a1e3c8f517fe0f1c7b44bff9cde06225efc1fb031129be00a8cd08543183c83785e9031212342b487c720de285c50d8a110e661e2c42d85450a9631fc219845b0542221247ad0c30c6a17740c48a6b0bc205a45ff87ed9b962faa3f2c1c91aa51c762f487e48dd741bc3e491468d931f1c74f463989ee13c4326448b8cba285a177c47d0891027632c809d18090ad6364804f097d0ab650d8a6f1421091e38e88e483130ad46478247148206243ad863517221fb4156848b05de06f455e42ad8eb628ec27086111ed23ae454a85290559058e22385dd0bc2136c0b18a9519c50bbe0c486350eb60bbc308860d152a15643ff879c85df111c8668798856b18d40c4824717be0bbc31c87bb1db6346c2db8c3d056a23d404b8d630dd617a47b4825317e61cc40288c2113a6196c24c8bf113592fce2028b9091eb062431a82470f76026c5ed841d1ebd0ad60c48635048e1eec68d82b51db616dc02888f5012e358c3758f6913aa094c6ee8499172226bc3988bf291eb062431a87bb1a360ad447a8bb8987b062431a82470f76346c15a8a0f1422348404b8c3d1ac534860c4824712ae23d688d8a3a856b183c47a82b48dd718d40c487bd08ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x540098011090210fc62387bb0c81130626085ad119913062d08013002a0044020803b187e236c26085a50b6210fc4b98919118a255c5508c150f76245a4b9c9730f7e1ae24adc015002600443ee86210f8609aa49dc7c31c9923ce0098015002223cc49d889f110600c467d87cb0c06181473148f397fa23ca49dc74f11e7255c0088013002a010446d87bf04d618843ec873111e62c744ad49379b5e32544188d7b198e28ba48bcef908963fc40088013002a227c44180310c82188449b88cd122e24ec47f4937891a005400980110cb63be4225889f110600c4020913f0c421a043428c55055622b41e28bb9126e16845da84631f5924ee5fb8725077124de75e8d87192a2ff458d8cfb114e35ea48bc65b0b5a2c6c3408cfb17fa1c5488e48fb940217fc50f48f5822204345a9803c91a71efc35990191ee9233e3df8593037e4442465c0dd0ae922ee15b8c2091373a9435c47ef92f638b40888fe28fdb132c3a386dc8fd7064c4694799801627345038a050eb629a2396c96d0016260238ec9d70016273207dca1f0c4a2822060c92b018203ea37ec79b13a91bae6a789d48d9334d450f46bb94121bfc50246b19e6a15dc356c45713e51aae11f8ba48c7718944e645958e16300a2c7c243155114562388473146112662f88df684af2a5c3c68b85054e095c4bb42b799d228242f589fe855b0c0454842398c92438210dc2fd172a0adc026806b05fa0e748158b95047a086a0eac7b5089101ae2dc806a827723fc510801c82130bf45c740f1873a013428a827480d704241ce804d029a291c07481cf00d603c40ea859908f610fa078c06b02123f0a035c3d5021201341ce814d01ea033c0358d590a6a14ac36286c3090212f4225863d107e16942bb855d141628245018ebd140d01ae0848a47039e01341ce814d01d2075487b804d073a042452381cf03aa053407480f100d604ea0eac2130472004a09dc3d5009a0e74084814d01d203d448c88ff0bfe2ed43628d0880d7006c00a897312ce40f42ce87bb0c8201ac7cb902518b504261ea810881e30e74078813383a22cca084c13b02122e8c088810d09021b142dc839d009a04cc0ea847b097a14f454984fd089219cc56682ad142d075601e8213047230fc23f84bd0aa22a4a099c1110226043408485b9073a01340ea813303a2126461f8a9308ba00f41098238893302642c7801b08ba094c24c80768b1f42947b341d5974604ec685844b0212044c088810d09021b142dc839d009a2ccc0678a9308ba33c40ea8213047230fc2c7883f0b4a0efc2bb85d90f5215742af8a09127225b447e8a071176247a2c7c7bb0c7a3b4a240c00b00d504ee08885b90902165409d847f187d04ee2dc859502760bc45ca8213021a11ec2c9826a890316e41ce804d01ea163c678848108f613022c7c01b04262cbc009847f17691206678845d152504262dc839d009a1b0c31a8109187e12042ca41098d860e740268d290b720424047847d0b1d18d612082f104e91656026858f898613042828a9284c7084c11d827282770e74026813b04ea10a46f2413b8b1e0e743d9834704c6084c549804d039e10b409d88fa86d31f741f385d88277013409d836904821ac446d855109850da61b4825301320b74673859520cd163e1ce804d028e163c5994269870a0c1c134461f83fa07ac32c86848afb1574505452d8f661ed47c844dd83ee1ed458286f10a061bda1aac00b13b90676307862513b9066e0ce819b06a912e61ea89c4864f068419343df9dbe28021dcc0151a4d0ec63de840b0fe50d4600a80110026233a165c7c50fd50ad63d78ad506a508560e788ca82e71da40b941bd8d5a0b2a0b1c16f199d002e0de800b0c6a12e462e841d1721035e4ff8c2113f9002e00583df037a1eec06b863507620d442058aa51d761d9c29985370a5a17742f38abd0b2e05a4089861f0b7a142c5528731063a058c15a8215043e2e921d8c3df037a1eec00583b10ee213845738f5f14722a240b481710772024c54a8a4887630f7c0de80970f7618d400584dd07f62e4449d81630e621d9c76983b089bb06f43dd86350a6e2dc21efcb4309ba06f43dd863514ea0f141ef44dd837a1ff489c4417889615e21aec5b11d7d06f60de800b09ba18d406b87bb0c12309420b84050afa2e44398863b08de3ae456984db036e0d742f0463b962621da30dc23d1e5d13765a181bc8957316450744178c6a035c0de87bb0c12101465b440f8956278a0dec63501ae1eec30481bd17221fcc30d840f0c6a035c3dd8609037a18ec26e8fdd17221cc41d884831d722b4c26381b70bc217a420b43b18762286c5c18a14876341bc85f878b1f260ec22ecc9e313ca433c61041bd837a06e42ec8abc8c7718d43dd86aa8c130044890440f8f76035c31a8be3081e2e443f986090c371ffc3be46098c6a035c5f1840f172218240b78ccf0bc2006c85a440f8f76103c838801504d5182661f8a8b157912a6270866d150612a468b86490d69174640186090f950dce39f83728afb1ffc627457b83e209322a3c22904bd0d461a487bd08163d7c79f8350842b301434882148a2b2e540f4825289cf274c1bd89c089bb002c4ff89fb0c6a1ee406b9029080a1fe43988c74881b19c449543c78a7a1e821b9c22f18f50d7e1d087ae86830f1c4f043278502) (q (ReplayFast.packedGroup 6 0x18fc241812b0021104e221801b00ea143471e43b9871e394a1acc3090f161e342a18cd9206e38ec516430d86160c3440684cd02fd0d467b48c08869f081419942f38c921bda161c5ef0f521f1c36a85ca84cf18fc31e803083ff00d401b83cb125104ee3ec82d10fb901061ce8aec8077104c008401da04e27f200ac50d0b01004e37d89ee802300ec7f88013002200540ff800b027600a47278013002a0044020803112ae236c01d8ff1120e0d440ff801d1d0e0f5470641ff80763fc4005896f0026005400880410062255c46d84c10052393c21f82f3119a065c47f87fb03fe3834750862f0bd230bc48c41ff84ce2fb20cbc8db00763fc40098015002201040188957120e002c4b78c1f06a100ee0ff8bb90052393c0cb803b210e0d42113c607040f1c143e3403b8076081a0cbce0d077e00a4727801500260044456819707c200b41f38e0d1fbe243a0cbc03112ae065c3ed41ff83fe081e018897312ad07fe008801500260f5401889570052010446d87310d6e00ec1a8873507721afc466877908ae296c48c403b8e6200c401d8956832f1cc43ee86210d31026e31c85728063004c00a8011006223fc7b6802900220054009803111fe0f54706867702f63fc2018c6771fe200a472780150026004401888ad130e367449d890e8063081c00980150022026c48c843f0052393c33b8ff1110600c40cb87dd044e0df411490af06b223bc3d58b4b069e10cc8234197802600540088c3f11b6288433b8ff1087e00a472782c316361f643a880150026004444f803107de28b4114837d17ee081c55388430136246444186670d2a3d0c0cb87ad1c02157c1ab8477020a0114613825f03fe251a0cbc43f0052393c0098015002224641148695110600c43d78b4b0866065c2b946679232220c01887a90f56199c3328357101a02c40cb85748587081c00980150022026c48c843f0052393c33b8ff1110600c43eb8df3044e0df411488ef17e21eac3328357101a02c42ff8574844f00540098011187e236c510420780260054008809b123200a472786771fe2227c4418031187e236c4ad8e0d070629844c3839f11e6288c3ec81ab10fa089c1f682c30d22243c12d87a91642081c46288250c0e2daa43ec87d18960fc41148916944719dc7f88013002a00444ad898711e6227c0188c3f11b61d3c3a88c4b07de288648787c304d5261e70680291c9e00540098011005a22b24adc8f30cee3fc40148e4f002a004c008889f00620f847ef8ef904520fb41f78917189523ce33b8ff1002a004c008889f00621f6c3ee8af50ea2322204dc0150022004c479809b061222b418083bf1c19026e04d8d6a922f2c6c3a785210d2d23ce00a80130022243c3e180150022004c48780290cee3fc461f88db1c9a3834135817b115909ae1fa8b5d06e9026e0148e4f0f5209ac479809b087a1a543e182291df123ce3d680291c9e02e43e190771df1026e13587b30f6219dc7f880291c9e026c1a887ad002a004c008889f110600c447987d916361f74398875107c21f0c77c837d1daa315462588ad101a2b841df827904023832479c0291c9e19dc7f880150026004447787c3121d23be3d687a917e21f5c85748e595b2126a135c6771fe210fc0148e4f002600540088041113e220c0188c3f15422ce413588cd118a188402283870fb21f743a88e1b1cbe24da04dc6771fe200a47278689002600540088041187e0eec62b890f0c421f0c550809a8cef1a2400a80130022002c4b788ef0aba24643dd88e50a121edc5298676898300a47278c3f002a004c46d8011098123be47788e591ca2ee2477c0150026004432d83d5122e3832472c00b157225ba455c4011e1913061bb837d0982243a304c2051ba61eba1e0c65d0559051e21d84d08077005400980110082236c47b402980523fc40088015002600ec1ea8bb911de3be40a388ad11e628da0a3c3bf0077005400980111c1a00ec1bd88ef121d00ee70680291fe200540098011113e220c0188609115623bc77c83010076390c0a388ad07820f147d68bb909d20ccc67b87c9192a246437c82ab16f623941a888210fb61f641f68629145d23967b484db11ca179431083b70fb21cc437941478602390c00a80130022227c0188a371b360f9c7408cfd15ea28b44248e50807738344778ef9060200440098015007630fc46d88c5073a0ccc19a81fd019e09b4214814691df00a47f880150026004485d83e112b518260148ff1087e00540098011006216fc3128adb0c821f641f082d121763be41808ed518aa22b430488ef0c4a17bc4bbcc95089e2cd432846098c4a1f643988013002a00446ed89190d32255c5fb8977077100a60148609119a30fc005896f002600540088041130e23143dd8aa11232376c70683d51e722ee24c3cc3f12ff16e452340298c12233461f88db00520714005896f087e004c00a8011008230fc3dd8ed31542188463789188c13002c4b7843f002600540088041187e1eec30488c5167224644bdc5eb185d18263dd848d002a004c008811f0c1216f46234609823e002c3dd801500260044304862112f600746ea85e9193223fc1ea8aad14ae388477b497b801625bc4bbca5b15722ee24b9cae50f7e182248bc2670f5d0abe15786f4898310041b5443f8b42004c00a8011008230fc81e84c10b42) (ReplayFast.packedGroup 6 0x2584496898b175615cc2bb84fb1c6203646c18def0cb212544ef89a113b21f0412186c302ea0e545dacbaf06d92eae5cd84f3065223c44b0892d0f522e643428e31022627648488579009a16e41ca8e4897370384300857889e72e6c1068b610d0a1a1c4f086590cb613ca5cdc8f112c224b45bd8b9b0f5238147734b9b92c223c45bd892d0d0a08144a144f38e1a277c4f18ae71dae1d644d0802b138d125603084fb09e611446f784949733115c2d487a90d0a2d8c105820d040a376440c8b7b09f613d42bc84a101be011a5c8c9b5138e30b484640a981c20dec0544b73840a1a125b8c37b06023b525aec74f156d2d2e36082fd1687149c3d047f38062099c3f9467d8cfa3bf24d1c78b0f221d0417489a310e92cee31087829663081428d8ec086ab18a4311835513cd2cbe3ff8401162e1fdc0d88fce833b067431086250bba2772596c0cf01992c9e6c39104964732d44f145938c42164c85087d89643353432841cd9eba0732582c62b1eba1942459c62b11652bb61c1833a95cf0e0c6f78eab0d092b9618380d9066d146e3d487ad0a35114671386830d0208142284ae18cde19c46784ad58a9a286a55ed1251fb509666ff825884af018412b40c78016031a28bc65b0a2d1fae00587ea951f03bc86f4a8d801630a23f1c3490fc50bce3b582f28fdb198c3f64a8b8b5a2c8a135c34904d52a2618f8b2c918b05ac89943b9863a2312190c315077105d680280ef863e05d2047c0ef011d05960b2808e82d705ac04741198232023a075c0eb011d03a6074808e82e305c404740c5818a023a061c0c3011d05d6190808e815f02bc0474019803205d200bc01702e9047600b811c94ff26bc61389f294eb26644d78e2313e529c623f85b90b3129be2d58baa945301345144a6d98ca34540474a6b8c4a280a4a9cf0b12a50c965fb86291cba21f2108c7c304210c8e191832492a700443b6895292271eb448942f38cda0acc1794a598f621ed41b881f51ed5292607f83ca948f03d48354a419a922c3477086ee94770c0432d83791b8d086604180850ea5043608682188e0b121c38246b99fd20ffc35c869f06ce3f4215fc885111a21745178a4b00c60afc3138565126528e62ee8af30b1628c633b86b686371ed418c831a8763121c68740c7863a102c1d887f10a722d043be8f0d05b20ef41e780c702e9289687e899a8ecf18f43b38c5c8ee31dc43b98010944708f455447e19f4a1f8218dc3150636400444d4a21837e3132128c25114010336066808e822b279c18189c4807b045401e457d8afa28024d1c961125a021a4cec7f3080a00424b9c7bf062a08840898c7d194d256e04a8f8c8ef726741c2898506f635843bd895b1342126c3ff840102e61f8c09b495b933a0e144c28d6106ee31424a5c7a108561e72497c6ff13551dee4ce8385130a0dec6b0837712b61dec005849b12e51dee4ce895b135a269c08987c31ca61dec8088fbd063e252c4d0849b0fc624bc16e8cb90fe218843fe89af0bde30744d1847b130f16e4513497393420c74729495b88020fd44d8817b1341255e39187d2927719b47c1489b91361aca3f2c6510fca19320abc1570751221e5ed88871856004220bc417097d243e18c831b011d0c96192808e874b243c1d289198722245e12186c1193a3ee47fb8bae921f1b043e082430cde121c35c410f872a043a073c12f026202c4073475f8eba1d7c00845af88f6289a11ac23501be0e142d745178e7a145c3c548ff8cb6198411944519012114452848f38eda340a477c6f10dee140c272452f8a5e1bda46dc39115d523362858586918b101c79648ad944a3ee212bcf850e1a095a44fca0f17de27b2441c63f002103b6076808e90fb18ac853477994d6023a3b2c75107d21f6a393c6651b7100c6202840300611c1681e88cf1c691b9e008824d22311a7e898911085e719b43b582f3120d150e85b8a1c8a131db43b7801087f30fe4008447d93360dfc4eb434393a60dfc4cb42f18b3e166c24185bc83ab07046054093940a2f2c503403f807e2a4c286850f2192024c338882c81ef1b0417e826e81272a4c2868503011e19bc23e40918f823fac7ec408f811e024201fc1d505e2024c07b87b306360c643da803f072e1c9c17e8a930a06143c177858901ea0d0c87a42f183aa2a4c28185088127024c0eac50d1525024e36186c106360c643d987b5152601d4281850f0b1203d41a180510a121c9c17881d5215a0246049809100210bc63608727072e1a9434f826d05e23b92284c31b06321ed4284847da002112207bc54306860c643d980f70e3e03d4077866d072e00fc3b2870500ee0bdc13b805108fa0bbc37386b28ecb143422f807700a22cc2382c7b30cda3c2c03a85031dca112417786af00a209ca2a1cef7152512a625486f90e323d82260c7c7143d12a63ac86c109521e7433686ef1c5a149a254c8010f7e287c38286f90d821a643ac866d1306150c359823d181a282c3b284c1164e12a23b2cc0d141600448008c411e8d1c1636082fd09fa1d6433687a10f7e1acc2948e2d0ab113f63ac866d0e361e8427e86ee8dab121c22446998f82090c36085428cef1d943b180108ccf120c1da8fc4820719b43b187ff0f723234081853122323ecc541462fa09e41e22a1c66d1d4d130604c911922621b04126443f8c7a))) (q (ReplayFast.packedGroup 6 0x2b64279908b184e126c64542c39fd20012015cbc10f8204641b3866f0d7900164098bc1082e1f0469187c5000a03fc08d8113023213cc337802b0d7a1a8449780fb043e0d841b38197008a144c2d9825f025a04bc17181c5030210bc3ff86c90f96072427d8647033b04ec10e40058f821f142cf800507c21b5c2008633033a1b22002c7c11026167c31087c515b2422c45a89a30d760014008863f0d921674296831d02f618bc16189e08b3b1f0456c908b082e3fec63e8eed15a624ba002c7c11026167c2ce87c515b2422c2d084170c7a1b240028ffb06de0dd4497839315a7087c279820b184d00163da852d01de0c7469d844b02f6001245ac7c10496427c35048138f8a348c3b086c90cee046c39887c1116a318c35d8ad30fb61abc40948b582361f04077848715a6318c35d44178db2348c35f87c109062efc20b811b1169105e37c8d2316362bc435f84830ade013c27987c11556167c7bb88230c4216842ff8ad90c9a422c29e80df082d2c6e35f84830f82075433b86b711d6119c2aa84230f412bc63e08d23048605d4578811b090607541ba4af1848619dc7e449058dfe1c4c4a08975120a22f44f04a699a460bf437c87a10d8a1b642f786250b5a325409d86511eba08724d1c6370c66004247ac6ff141923762028fdc916b19dc1d881188f3f19dc0cb82f50f3d22c624384890f7e046c5a981188cd70c2c335484b842603da20cc395083104363df903d0b2e0444086869e8c13121c24487bf11e9106608988ad1f72121c077421d8dfe1c5440740fb8c1203ec497884b06fa1bac190821d0c1203ec497837d0dd6212c1f084010d9225cc0ce421d909603ec497837d0dd6182483786f906421074190860b0226106467f821d14e21b2a429c6ff0e2a25d45938a0c909703ec49783832115208e37f89fa8db31bfc4f740fb935e03ec1c189c281f726bc07d837d0dd51b5e1fe83ff00211a1e18a90f08c171f0c7f5832081f718243058a1706423fa44b98401182a1aec15b80fb0d9227fc2ae8f9c8c17182450b8a1106420f842008aa30d911826578892f070e13ce37f899489db18f47ee44958ffe1d843ce852b06c5119e35f85550f390fbe3ff876107f6208a186c2b706ba0ddc0a38467061a0fbc50b89ff141215743128f9c87df0adc3e5430d856e1f1c57b894912fa43444ea8a1713fe28241cf83ed07de157407d844f18960c343ec86d90b95119e0a382b708ce1f1c56d8a0888cf051c0cec7dd02ab189435d4147856e287c36487c6817f189462a40ab815606dc00b40aba1c606dc00c40058156051c4f1885b13c213b44788961125a18945fb87dd02761f644ef87310e8219b400280bf0f521eb434084670f0e416c62540bf93c6216c4f088f112c224b4760817f098e2374340865f1ad9001609d87dd060e159400280b302aa06740e640058aca0c1c00285d309a2228444c8837039a069c05f40d58232166a05fc0d5017d07365bd8595041a1a1a055c14713c602ac65889e4833b1f7409d8a2f03461b5a055c49513b6051c4ee800b13ce278c42d89e10c1e02ac52b83d907ae136c0ce8e5715e62fdc53e903113bd02ae0a389e310b627843e2849513b6277400589e709da0ca44788961125a1be438f8bfb0d0e05e43d586610cbe08344128063102a203445888530c1602ac1c28ca306f6073459089c68157183c00589e7066a39dc75780cf1316073405586511a9206720a3c14713c2349437f84f313c9051e276832911e2258449684f313ca39840a389e700161d6c3ff89dd14d2271c6168cf5104a119c32d89df0f72450c0818fbb1c65119e3048684878f142c233414789e62794276814710961a641e38cf5138d212e19489a121222b9a1e3ce6111e225844128aaf14a21a24194892d04aa1a644e38c2d17220dec76b8b711c22081451682331af62c040908356828f13cc4f28e6109da0ca44788961125a277c32d86852122082c102861b028e320c3ee414793be196c30d82fd17fa1f2437c8e610d9e23c44b0892d109606647ae8b710356068c3af8c95104a2dec557889904622c441e38dd3028e174a1e3c9dd09020f1c32a484b8cb6186c5fe8e6110fe33d4593461b96361d3c79544f3892a296c4ed44ed892a276c27989e309da1a043898a5b13c913b627989e309da0ca43d5865b0cba277c4f08699134242446e044f38c36279c276834912c224b43858d831bde1a044ef89a10cb213cc39887d90fb61e3431881ab1cb621fa279c2430f8213ca30dc4ed092a276c3de861b13c61c2c6c18def0d02277c4d086591b02090c279c6bd09e62c3a30dc00b13ba296c7d189e489db12544ed84ed0f522e6c34044ed865230b43d789c706f60ca4616849513b623c449686590cb6198432e865f13be27845cd8def134222d4005861b13ba389c406885f109613b245acb9b1346278c52d88b513c92e6e389870b13ca296c4f149a3938e279c5b88329185a0dec708854b00c2268a30dc65d13c2196c4ef86590f72360489e80af0c3608f44f189070d6a13ce23786c30a922762276c4ed043e23fc7978cfd19b21e344f144ed80be0d4c1ab83e1034e32dc0ae862109d912565cd84f3175612544e3837b166235c44788961125a1ea42ae8dd9222a1a044ee859513ca1c944f14bab81be29bc2bc87a91c6112565cd84f311e2) (q (ReplayFast.packedGroup 6 0x1ed4338866f011e103220aca070e6a28121cdca1114361ccc50b43619e8a28421a2d0f92096150c51b88e685c3114c34242cf8f161e4415382c5149d0b0e07280031f6909863868682844b188c2f6853f0c99087633887b68353286c7818a16833b274c39a89d0832f19b485e4159861233aa0abc99101be27da07dc66f0231020634a82cf0d1d001607d8d23032e1884002873101021ffc3fa8767006102060cb80050a4a03ec3e28713033900160cb862102ae001460280fb02b21f1436c87130d1e11bc2398081033b1b245fe862b03510206279800b0f76020441185b70b2d065e0ab84f301f605640028c051a46065c005819d01021cc43b488230d1e05542db8c60832f03ec0ac87c50db2001460286c916ba03ec3e28c950d920014602912515fe065c429419d82b21f1436c85ad000a348c37c800b0ffe1aec2f7864d0a7a1e743d182fd0d95065e0ab84f30f8a1f7467d83e1120a1bac18e8e5482af001460280fb02b21f1436c85ad224a2bfc69186f90dfe065c0ab86c9033a1f6464a873110a63d7445986551a6e14f4240894a833b03ec0ac87c50db216b40ab86c90dfe065c0028c05224a2bfc3158c9510a5065e07d8005180a1f145ae84730a821b24347800b0a4a34dc32641638b7201341708be7039e36f46ac801082b303ec0028c05224a1f140ab86c901f6029c2468aff0e26348c3c286ff0e2a25d40b181591eba2d320b1c7c502ae1b2407d80a7000a2bfc2d884f3192a214c67c8cfb02c643a4375415997fa029c0ac862b164e28bc30288a304c1056664a8de10ca9055e3e2800b15721aea0aac63d110503ee00288f481031b642d487c50d7617d461740058f8a348c04087610d921cc40aa80050dd6066438987d90fb618a41f681a8810305540408d230df21f140ac80fb0d92002c3ff88dd0d761e7431085ef1b4103ee0aa8d230df21f140ab86bb0f9617a42ff8823032e18dc3c180fb16962bca0cbc09502de268c2f0415782b21f1400286eb0c4a17bc64a844f0339055611281970a26348c33b86f9010205643e281570d92055435d80050e26122452a86b70ce2093410e8a68844b348c33b86f9010205643e281570d92055435d82f50f42087629e839a82b3348c2d885a50b5a13cc4118f3b0db1055e3ff84950f3d05563e286f91a46020433b800b0d9205540ab80fb05fa2d2c3d087c500161b2407d87bf000a1bac0b183e71a4619dc3ee862102b20dfc27988d30912182400885590b3609042838a3882b31f1400286eb02c60c241f3868902b103ee3e280050dd6058c18483e70d1203ec0acce110585055e00286f91a460204005815502c61f1437586c907ce19dc24186b7043e055c07d8afa82af19dc17e812b0f4215540cb41558df2348c040867702aa3eb44a585570a4e141c2f241558cee1efc1d881710ce229545a940818f8a001437586890e26348c3c286c101f602040ab800b0d92089420a897506c2065c2898345043a055467a815912090d8620a89750f8a00143758d230d8203ec0ab800b0d9208943448785033205541f38360882b10543e280050dd6348c36080fb02ae002c36482250e26105c0cc84ed0c520872276c7c500161b2467a908b077e058c1f383091d1d105e3e280050dd6348c36080fb0102055c00586c9044a1c4c0cb8513068a06a220ac6ff02ae1f1400586c9000a1bac69186c118aa0d8620b816282af055c69187c501020d8400884150d9218fc7ee4415882a02041b0801103321f1435d8d230d820014375871302761f6462a8163005e08743a58417877e447a20ac7c50d76055c20a8d22844b3844184822502c50d863e286bb02ae348c1b084158c4218947ee86c886c31f14691851302ae00143758c95033a13b4364419d8e2633ec0ce41578dfe348c36087c501f6055c1f786c907c20d1400286eb0d121e144ba822502a90d163e2800519f61baa112ce11060205661df908a82af0f8469186c1125e1f1407d8081000a1bac344878502c60c2437f894112ea056457d822502ae2d7c36441578e2a0f8438987c50016101435d81970a26055c407415982c60f843e286eb0332105400586bb02b20c241d440818f8a348c36080fb000a1bac34487130f0a0af404083e107ee100c3648af502c60c2476a821d00aa3a3c0aa42c395ea1f743898d230f0a18ac10e80550dfe0552040c7c50586020436442c39a461afc36c87c50df2002c7ee90c70d76188429e85ad068902063e280050dd633ec69186c1057a1afc36c892f0e2602040d4cc950439058e37f89e082ab25045af40818b5a01f40408629153a1f6438a8936800b348c3e28005090e03bc16181550d923f743e083491aaa2db20aac005090e03bc3e082c302aa046c1ba8243125e1a942378813082e03bc08d8375043e0dbc1bb8d230df2058c63e84f282c716cc022825f1ede127a0aac1550586001424380ef091211bc20b87c11a4634e4008837506da0af407f88b102260ddc36084f3125e16cc0228e23093e04bc70d84f51576058a0aac2c3000a121c077848908de105c3e08d2302aa34e4008837506da0af407f88b102260ddc36084f3125e16cc0228e23093e2bd43ee812f09ea06a40b1c18104390556002848709121f143ee862106c2058c0aa4361800a121c07787c10586046c1ba8243125e105c10f87d518fa) (ReplayFast.packedGroup 6 0x28848734547904625f4416854712b120b6411897d0e5a17bc3ab8e709047260405180a50ffa0f544ac878f06f21cc45c6895c90271894787454780f201ec02b807d00aa016435d8b6916050de603c807b00ae01f402a80590d762c0c051809f06f2151a3fac19312c11fae22f858086371ecc18d47d592da18944c047a392ba02244a8479f813e02942d4849e8d771aec89144958b5216cc24a46bb8d761e7c1ea897c8f3f015c03e805900f6015403c8b1d101d1e2e00287c68d771efc35d897d224619b42234769814602947484447888e1d5e2d285ad0b6225a44b28ba312a1111e6c28e710c4217a42f7896d088e0bc235dc66d0c3e0df41c1895d12b219ee18a8f828c3f09541ea81348a7f115c25044b9862a24ea24ac96901ea25421d6c66d0d7a3f941b843399cb60ba2161ca1f20fe076a155c5890896187a072c90f1059020e04186730cea05c435b8e571f59020e35b896b0929000e64a80e5004a064c1818ab90f921f2c15584fb102a19ec42687af02be020c00181d90759057e3e580e520ea41740ec85c7010703943e482ab0f9613ec0c98025105221ac40a884d06062c747f080bd02be020c0d186ba83cb0e4429f40e586060ce43e5818500462a6c0f2856d016a0b0c1c280e485871f2c3e484fb032620f4730881483cb2a6c1c283030f92001436783390f9606143e484fb0046064c1818e611d822054414884d107a21ac1618fe10bea29843e587c9060615b406c87af02be068c83a905d0972079235dce9520e909e63de88868063002c35d87ff00161aec55c87c9000a1d6c3e58ce90bd21be418186eb0eae0f8483a82790de219b45018bdb00611d5e00587f10fea1ef429889cd08820dec73b46eb8de61bbc13c87b118320e9a35dc7c90e122ae450344b98106057a0c9c3030d76033c19a838512a20dec4ae8057067208140fe83771afe25546b28969122a23643e487cb163a1be400287090cf617a44bc87af05fa064c4b685c71ba608ee4348fe08327064c25c80eb047609ba36cc6c11ef11aee6b289690f9617a42c28589089616842da8ea2887310dc21c4619862a08847a98e528afb169452f857311523b722a2c45f1aee161a278c9d706fa26c225cc6c109010b9e2a286230c99072e50082e70aea1ea40e542e78d9e1a2450080d301ba0dfc50e8981122225340e587a90f5619847738e270ae6331476e881910be21ec46184570972336417388ff00960d5c1a9903502420fcc81b85450cad12e63c6879119fa15143ab40a997ae0f5405442f1921e1eda054ca010c0217f450e8981122225344e282f1097213c405486590f56196c33e8a1306ee41b41c187c1136212de361824302ea2ebc5a840a9940218044e282f10972049405484b689e307342bb87a916e6376225cca01130224444a689f507be2e642bb42f1938a280430085fd143a2604488894d01be03642b8899b039a3b9c09286850e1a082c6f4881b008e02a456089f481530bc409280a91439072e17889d71402049450e81c7138a41b41808c8501c2037c4cd84b9015312340e580a8897328044c08911129a27d41ef8b990ae50bc65eb83d5140204944e282f1096f08d44cd42f1938a280450e81250e1a2604488894d023e0bc44fa83df0a9a2a64250820b040a011c5ba846885e312340e583930b72314483c89671452073c0088a270a6a36f2054ca01138a2604488894d13ae41b418085b90666082c05489b1073a013472484b6859f1f0c55041cb93ea071c5eb8a1d024a1bec50c81cb059e0bc417ccead14ad0bc630c85b502261f0c74d8dcd0b0e117c08c42cf943a049437d8bd71b12071c4e2906d0b6a1f3c2c280cf0115072e4e28a1d0e1a2604488894d1402072c342820508d218044a18594839728044e2867f039608d4089899a839727144eb906d05f1071e1ea8bd6824b28745eb86830d020b3c092853d0a9a15140e381cb097107ee3df82f0839727d422581fd130224444a6820b040a26c40fd856908a6129c2ba8a5f101215f440d804b0396266c02684c48397072c3b441fb93620ca44fa8179089626044a68a0103f616fc2da8e6f0b0e2bf430b80cf05ee13c44cd8e9b039612641c28aab0c4e04c4509804b094a3292278c6eb009a11bc0ca41fb83f6282a0e3ca1d0a9a27d422585e90c0239bc5004125943a1a0422581c70bd2060c2f886010caa282c5008621024a0f542db8e84838f1e2c3c882c500ba26044a686570c9a071c318808710ea0ba477f84b8859f28743408981129a0b3c03084e909ee13c46f886390cae1e44318819f058a021c43a82e91dfe2a4c4e242cf943a1a0434181fd17ae2604488894d0d76082c102820d13620b3c5bd88250a9a207402586d91402237c6ec8f4c8ed30e1409844c58b7212f4262848309011b662a689f5122226044128889089615a422d84331712033c36c899b0dd616ec17b8afd0b011bae1ce804d172a09b4361821f1622284a36cc3850a9a27d4488894d025a04c407f81c91aa612945558a128d7712e45eb46b789b63eb2352c7bf0d6518be3308f228b3b151439b88168a7f090c137446988d21b8a0d2c815104a21344068435034914ce4d389bb005a2772296c0eb0b0d11ce00d867508e513ce3128a0689db0c8c3db44e5862a3acc48744958fd643147b444738de21bd429984e4882f)))) (q (q (ReplayFast.packedGroup 6 0x25a423785970b6e05142cf415f81ce02c44ae812912aa057c4b88aa91f92120c33686710cde1cc473289790cee1d840ea8d45130223142cf8ef312c1057e07380a3014202940af8961032625e43c787310e76260439683fb0fe21fe43fe862112fa17bc3294193805204a44aa809f014204244a8819312fa296c4b485b10262037c32741938252255408489510052027c050819301fe091c097419381ce028405282470caa195c31085ff05ca25a2084c2fd0211057e058895d0252255405080a502be25f43b489790d8a064c00187ff12b226043ab865507ce189432b8621154625b42f4879512e9064e094895505fa02c44ae800312b20e5c13781fd152e1be40028f790e621d6c51b898082bf064c52b83d902bd064e40087fd12f2151c4c0415f8252255453c815f12f21b1417e8a5d1e4d057e058895d0612028c05287911cca1be4398873b0e662604375897481cf041c073896100f201ec02b807d00aa01643df8b03032625940af8969016225741f3854712f20c240148a3715f61a2c3d7855d0b4a39c44b685ff0e4a25f20afc12912aa02c44ae83e70a8e25e4362830900aa196c17e8a5b0f5e25f40af8a3715462564398897515261c6c654419380f201ec02b807d00aa016458187b10f762604167819312b202c44ae83e70a8e25e4014809f014a2a4c1e98a3715462bec398868d12ea320424f84ff0b4212542c342cf92d216a41bc4193816225741f3854712f200a40c9897d146e2bec52d868d0f3e25a2123c12912aa0bf42d685b112ca2544084c39d171d039e3d8807d00f601e402c805500ae039c3df8b030212041c2a38979154625d42d289690fb61f743988621048e0b3a084c07900f6015c03e805500b22c0c3dd8981154625d4084897d079a361456d862120a225b2167cadb12d904263d8807d00f601e402c805500ae361431087bf0f7639c458189810bde17fc55187db158625b44b489750e62091c4bc40e781ce0b3c08485ad12c90b3e88780e68213041c03e807b00f2016402a8057021225f452d89790f7e151c581410980ae016403c807b00fa0154094895501ce041c2d88951073a1efc5818ebd021225e20b2c16500ed039e07381078f762602073c0a1014a195473886210c4a1f5c2f4896d0bba131c051807d00f601e402c8055014a015c3c789790e4a1adc4be8a81101d02c60588421059d02c63e1812912aa0e4405889590052027c05080e712fa064c4b08aeb18a20512073c0e7020e25e20a2c0ff0289108607780b10b4210842d685af12c910862d089510b5616cc4b4896508be34142a242cf825225542d685a512ca25a48848229822636ac1678dbf026b14d436b41078142029409a8655130218845fc40e78142029440080e712a2187c223865481cf02c44ac8029013e028405285b10262195406f862112d22fe473a87d4816304a44aa809f014a1d5c058806b12ca12842258379045102c64a8875706520d24014809f00f2028402a842112ca0de4098812f01ce02c441c8106884325443ab8029013e02842468131025e02c403c807b00ae01f402a80590252255407f8fd316060ca41a4891511b21f0c0838ac71082211410f88571c4e22545888477000e10cc107868486f3027c052853e80530de44bc842112fa00a43fe89810d7604d42d346bb825225542d085b10eae16b44a8895912ca0dec026895d17ce044c6de8a27039e259c29a801088430de43b489788053193c35d8029025225541c2837b12a2257430f8d850b4216b44b281131b56108451446bb8f6a0f5452b8959070a0dec4a8895d0c3e03bc6ba8d850b5a11ec4b240298052169e4ae837b0c9d00a60148951070a193a09ac1351cc900a630f837912f202840148dbd0b722a2c4b24029825225542d3898106ee00a409489550226259c4d18fb112d900a60898967042a394c7cf8a57005203bc29a8d748b4f1ef42008bf90fe2085429c8b7920210de61bc8959070a25441bd895d0b4e187e05286211a9a25a43e181131b7a167c2dc846f18e225922d3cd85088f04a44aa85ad088e1b144b24447825225542d6816312c90de61ea897d0eae02840528e710bd217bc4b68b1d12ea305c32a4229a02e25a209ac7310252255404f80a50e6a1cec4ba897104861f0433686bd161e11bc36185a680cf019c077412982520e1c4a8837d12ba0e0c4ac837706f201e403d805700fa015402c86bb160609543e182210226087c52c83d512fa2e7c2238974825301e403d805700fa015402c86bb1606028c04f825f0452257412a87c302520e2c09a41298f46254403c807b00ae01f402a80590d762c0c051809f0c3e25f412f822912ba087c70e81fd01421fd44b0800312b20c541b6837101fe04a40678b7c8feb0c747cd47a380f201ec02b807d00aa016435d8b030146027c30f897d04be08a44ae821f0726088462887f512b1151e39d8e6486f30de44be85470706193e1ea89588a8f0de44be854712f2260452d89690e5a17ac2d2807900f6015c03e805500b21aec58180a3013e0284052825f0c9e08a43108bf912b90de64c0837912b220b41be83870f4520b61bc8959130201e403d805700fa015402c86bb1606028c04f825f043e08a44ae88238f7a0c5443643798a8e25e44c080a3013e0e0c001837904be25844ae821f08160c743de83750ffe) (q (ReplayFast.packedGroup 6 0xf54005807f00d6073c0b08425077e05ac237848308f611fc00882f5027205040748d1f1526155c262850d02a61e8451f8f7282732a4c0e7847f00220bd421283bf03a216e403583990aae07940f686210b3604e426284ff0a1642720f6c00b085a1e9c67386f90e621f647b041e588fe004417a847b121e1644495842d14fa3dec2f0416b884a073c2dc816b05ea2a4c2ab84bb0a1a10b43d3416b934600442aa816a82c30f545d18129186205ac1df816082d716e471a8599090204e4261416187aa073c005807f038a2e8c08f848308fe004415e802900662f5c736883f21f20d142d2862b06120f9c1b08b771a1a2c7c64a8e6b1af504a631083d5174601fc1df800b06d22f5a073c7af0f96122a058c033027625da03fc3d500fe17a460486fc80ff0f543e589d4807315745dd4035806a0df41ea83d113aa00e41a88ab9139900e601a837d07aa275437e87ca806f1be46064035806a01ac1ea8b36806b01ac2dd80f507aa2a4c4d784631846160a019c035006605ac4a480b1127a00143848187128900d60b587c9129100ce058893d007205840948925007e2484114894502d62524019838706fa24744948a4707a607f454a8f25128100ce0148931016224f401c81610252249401f892104521be40b5894900fe00dc019803511a2097412f81fd054e0bac43880e712520d5c3d58f090d262942073c161025224944988033006a0e2c52380e7212504a60b58949016224f4094892103fe08a44a2812912420bf4058893d0d820ca401c837b1252079448c81ed057104a61c18ad0807324c4094803883ff000c496833d03fd00e64a280391261064e68e8010807305ac4a480b1127a00e44a6800b0ffe298c49c80a1800a303201cc1610b5a05ac4a480330072127c29e849d089600dc14580a1048e248416785e90f8e19fc6138193123a405c49242cf82c200d42c085890b6e033c711891c851705ac4a480b1127a1cc43ac87d9128219145b740a1806e00cc3ce87a105c6108c17e892104be0e0c050892483270e0c70f416b82d60a2c490838303250a2e058893d048e0a2c48e82cf124a0dec20c8928859f0f6c0b0428b870a064e1ea892482d70f5449281ff006e00cc0b58acb124105ae0b080b1127a296c4a2812901f624c20b0c935059e24740c9892102c22534058893d006e00d4145893101f624a41bf835b03fe05aa07dc4830d860e442c788ad177e03ea167c935016224f40c9892102e624c4145c5a9006600e470c42538f8231f433b8fca832705844a680b1127a064c1be8387070624a448e892512e60c847d889388327095449a81931252094c492828b123a02c449e87bf1eb224b40b0817b12990a2e01980350b563a4a129c93507aa35944a44193806e05844a6803506b60f2c0b5c925077e24b20b0c16b124a02c449e81611262002c49c81930d7e251465a8252832702c40c9893c84a70f544a44161926a05840058c35127105ae0b58921016224f419483830fc607fa0b5c247126a002c49c85eb02d624942ae80b1127a2dac48e841912520dec0ff4247816224f436086c3128a08a6094893082d702c449e816b0d86064e6ab8941001624e41ea8c1f129105ce36184830b7204320b5c93502c2002c49c855d17a224c20b0c00b0bd624e20afcb3d028b05cc0aa4129891a16b456441078f860e5454440a1870e0df405040e7819e24742d9812c81973054114847b01dd02c601b80391621028648e83211251027e4ed89e51e72277203ec297051e05ac0b084d900ed01ee3628f7880f3314c29487a480b309d413b823d1e2d015e065863712be2b3c6a2405591ae0ae4378404b8c0e35ba010c029004239f40254029813e087c01480e7014225e40a280b112ba01541f0835306020efc4ac4055813e087c02b805900f201ec03e805501ce203c0838b9f12e21efc050897901ce051409483c512f904a604f812912aa087c02b805900f201ec03e805501ce203c0838b9f12e208f412080a112f205145b7815f0e621d8c33b87d91502231431084c70b860a2c4b6415f96de17a409489550d82027c11e8241183e25b41d889a30ef1041e050897901ce05144c0805700b201e403d807d00aa027c10f87ff07de0fec5818c7b0e62041c3f8414580ae016403c807b00fa0154407865d013e087c058895d0052258418486e50f5e1cb42ae896914b6307c4be40e7814225e4014805700b201e403d807d00aa027c10f80b112ba039c5818c7b0e6205144b086e515f626041f087ff19bd051602b805900f201ec03e8055013e087c0738b0318f61cc405880a112f205147a483c3192105161e2897d00ae016403c807b00fa0154014809f043e039c5818c7b0e6202c45b3825301321a8c050897912ba3eb41df87cb0e3625642f486f30d6e0c04220896d1cee3ce44b440e7814225e404f821f0162257401480e712c21b9457d898107c21ffc57140e782522554052c6c105fa028e27e8fac8143028c0528e650f221cc437c86fb0e1225d44be80a112e2039c01480b112ba027c10f89810dca0f144b040e7813e04a44aa8241043e02c44ae80290f72039c1f08afb07f62582073c09f1f4a1fe2050ce650e62027c10f80b10d12327c4c086a30de21ec433a8f490ffa1fc204fc15f12ca16b46c2862102be25940738029013e02840528379093e) (ReplayFast.packedGroup 6 0x3e4555846197ee277a0f5cd430c8a294c2c283c5083a109c06781eb1a82126c5c841eb873a14b46a187690b0216142158a5708c213fc07586f503d607c40fb826f0f6e1efc36347698f9e350a327c485195914b6339867501d6193c2964195873e128c3bc839d009a1da438f82f9051a065433980eb01f205320cac617051a3b340ca8f31029a117c07c419581d611ec0ca477994a6126a3b4c0f30265128e30784a322751d9e3c187bf090618dc34f44738f560c14183868500124432146c61715fa183c146847282670e7409941b785d6056443a41af8a2e0afa0a7c1af036e053a15fc733095a43ec6f8878d057e0a923abc47f00211cb630280328e4b1d040e346ed808e20740d84445888a121488146eb83622abc11846bd9c5a1e0c55586bf0ec6233a35dc8350d6f2a9c0d846a381de04647b5468d88221342345c63d1b95193e7c586170b09087618c821c8c97023c2c246458f9a430438f42ef8cde0bba208c867038d00ee208803a8c772ab430b8a568c3f06fc5ac4317862e0c548684607937e0dec4e845f998f6284a2e8cd2f0665170e2e985cf079a17c40a945bb9efe03d44668a928b6707540d8457d83960522019c1a5029100a601980290af916be0148d7288d300a401984688b4f00cc0148b98839b00a40e642bf806600a415f4325806600a41924451805200cc2284599806600a443f4595805200cc59342578052095a2c8c0290b29160e0198029201d151e01987e48a8700cc014887c8a2b00cc014851486b300a401983588a6300a40198c6a8a5300cc0148edc8a4b00a40198cba89cb00a42e844d780523c7a262c0291579130e0148a4e898300a46e744bf805200cc45e44a7805200cc25340db805200cc06d44958066251a22ec033114d111e014803311151106014803316bd10960148033206d108e01980291b1910860198ee6883f00cc0148ef4883300a401985f8880700a47c443db806600a468343d1805200cc6b3417f806600a40bf43cd8066374a1c0c03300521f9a1bcc0330052237a1b4c03312150d460148830868b00a448f415b806600a40ad431380663802186c0331bb10b960148de8859f00a41c0428b8066389a12cc02900660962132c0330052382a12fc0290066383a126c033005239a2123c02900663652114c033005235ea0ffc033166907be0198d52801300cc00441ed806620220f2c033005236920eac0331019072e0198a4a838f00cc0148a2c836300cc0148c4a834b00a40198a2e833b00cc0148836832700cc0148826810f00cc014808682d700a440a4159805220a2031c02900c5054e0148824829700a4528414980522dea0a3c02900662082095c029146504a64d48ebd13590496019831281bb357c509409f8d8a12ea046c6f70a6223ba03fca130cb6049202bc0570c42120c01a800b02aa2e743bb843f228602342eb809f056e01fc89b86f1098e1be43e380d71cfe282204fc057011a18fc01a8aab16b22f0a046c05702aa450c01a8777087e2e74005866d0dda01fc213841680ff41bc1ae82b700fe035c3e389d51412285c1858cea80af00d402b808d06c6027a046c783090632dc4838d5714c6100c361841f202a02340a4407f805200cc6a88af7056e41bc06b87c713aa28244d790450916285c4cc8a7300fe157401c82091e86218406e81a4813f015c0058783077e0f5415b906f0bb2035c3e3807f93aa28240ac8a1680af00d43df848300ae07bc03f859f12be3ad41ea811d0252027c5498ccf09a6179a094c3970d86120c33b812b1c5a3f2400890210aaa192c549826509fe12fa04fc09f17ad0476361866d12a5027e1df809e80ff00d43c181fb0f7e015c0f7890f0f0600d408e807f0cda03041df83d515260c348a084d3168901fe02b87bf03de0bc202bc7bf0906167c02b86bf01ce01fc27287b681cf19bc3388d4480ff120c3df859f0362075402b8a930fee200435f83bf030e1e0c4178a230e62351422e82ef09ae051c15b87db0f96434202bc3bf006a015c24187bf0b3e03fc0cc807f038e34cc04f85bf01ce150c09489e12256131c5a24129805200cc51b8e5d0c52274482f88372256310c69240e79a661f5c073819d1b360d6c6a8821f1f91039e4f08ce113c5027e04f8d330c4a105203fc05709061efc04a866d105e1af43618d190499015e01a84830f7e025404b877f0cda01fc68c805680ff1e0c01a8731012a025c3bf83bf013e0d7403f40a98f8e1c242a1407f815201fa04fc7d918c618ec51b89dc80ff0d744eb81cb133500d65d1807f006a01ac1ea8129077e0f4c1e8811f0296027c184815309060c2415b87cb141227fc2ae85a50f5e039c6628659016e1304483876b0c921f420a5c14b0d7e05820a5c2b70f96027c50489ff14220c240a54153856e21dc3e58a0913fe052e2ae8d6a8283073c088814a82731ffc3b3819282532a4c09c800b0b7201fc01a806b023e054c09483bf02d611bc241814082d701cc2cc8e9918ce1f7a0a9c3bf00d610940a981618b721fbc241891b207a19c407c41538aae109400585b900fe00d40358399023e054c0a58161097611bc0a0416180e6319c27f850b0bc9054e2ab8425001616e408f814108de12ec27f850b21b9050668f80b713be2e044d040b7805200cc1848a3718aa0f9c6cd8ed50a4a35e405b8c9a8273))) (q (q (ReplayFast.packedGroup 6 0xf3c68d89ba879f029c47e8e61000632544ee85950c56372200bc0170f86373200bca53141607dc50189cd14b6281c6ef89dd16ce201c7a083cf002d0c664dd831917850c7e7308594852f063400b408d811a07dc14b87730a723d0432042978e6218843ad8646811b2d9c4ee808d0c421eec50587c3103d023633a801b0e4202320fbc2970ed619d453285df03ee14bc26e42978d1219d4367801b14160a5c1f0831f14121f6c39887bf09da27742a189cd1fd22f0218fca0b0cea006c18f8711139a1efc276870e8e23006c6ad431f803620246ad89cc852f282c14b89cd063e2824388880986f60f544dd471194160a5c4e6831f14120f14387c9dd0e1e19d4372821f0f7e23cc26e87b68e1f28fc505431f8d121b3c47e854313ba2d9c6e48cfb0e621d6431487db140e1f243e583ed0e1e1c4439642978cea006c3e0831f124609241b68d5b1412209c4ee8b67052e2022413c003071626ea412c5ad0f0627aa2a1c30907ce0ba447e8c550c5618a47088543088120864ee881f98aa273240aca05000a3492406c7b90e7e2032407ce61041605241348421205d20365fc8a09101e090c40689dd006226ec2008131196e3f744fb8a051f26281a407c80d13ba2fe44118a09000626ea406d135063a2a943ba81bd837a0042404d03b1fc91fde3e18ac48fdf0c343d783070a521fae54f85768f1b0c7449d46dd9e9e31ea076c7eb01d9145e18e80ab07790b1e7c28e870df6216c36e878d0a2e129416381a085bf0b7c0e085390021191e3ec8a0a8777366c721810102550a3e1808e1082cb408c331861b07762a8c62b81ab0b3101f614a828f00fa004426a8e1702c90fe614a8199002213547d643f787ee0fe2274c3e107f62bec4ee43898e26052a160c9f7153227aa0dbc7ef02630e2454982e9134e1f944f58045026207f412e8c951a9613a416088fd0f920aa438481b68263011417485b1071623f41df90931526277406784e90f96388c09880ff0c8e2c5c50587dd0fb2331c25f47e595261f2c2318e7289cb39740d284e485d31f9417489a7070e0df44e683890fdf35944fb4389932203d45238efb03d20882174cacd0fca0ba44e6837f13221f2c2f4901c85d31fdc4f587e504aa23f41c48a071526325440184e902b221d42a6870919da2e9c16282e887131fbc3f287f713d62c7450286991406196c784834904aa0ca447e811f071221e464a87c90e2a05aa3f7c7ef0fc91fde3f2806b13220dfc4e68cb1140e1fbe5978a0b0fde0efc4ee47ef91fa2c7464a8e61140a33e434c8a030fcf196c30d85948fcb26ec1c2899106f627341bb8c510e73000c4ee44f79e5206c2185cb8506160d4a0ecc70916ca3c94692865d0e7213dc0a4885d1132068437081d905011f7e3c68e7909851f460eb86ea8ad727dc73088fd1d8e0cec19987cb0f92033c18285e909f605240e586851ee2112c71289ea8a8343a44c843518eb21e82076c5810b0a118c0768076861f2c14227859881632c1405842678f5e0c44187413f939204fc4e8826713a6002c4e68cdd13aa15ac4e7873317521be431d4267827e296c4ea800b0142273209fc5b7001627342d088ed13121f444e785b51392294c4ea85ef196a30344e98715027e188413386510c9a0d4415e81c90a82069209fc75b027d1f564878a6c8fa3002c4e68a630ffe274c65a8a5313a912b632d8b1101021baa15fc4ad0fda133415f47cd908604123d2c3871bf515c61058ae70ae22bb23b9c77302a91e8e1808eb0844b01841128df10e16152c2f687910c9a0b1431382e90f3f021c43a45f3899217cc2e5479d8f3a3cf4258873107aa295c1e28dc30a0e434c52282fd02f51e76258880112ae295a3cac9a918ae26aa103c603040d1dfe4df80df13291de60ea889c8ed319c433780e908191cfe6aa8154824b108c09246f58c4a1f7409d80a70b9a068c2cc4645816605f40ae430f8f5e1b7436f830f099a132413d857c8af704ec0e3452d93fe0adc61a4525883e0522279cabb034a44b2251c21d011d120629a8371038223aa230c2d50af510160f4824e85f321940e340ab831a02aa146c0d901c215f203cc2fd0d8201e43594215880a08520f5c3d5010506560ca84f281070f140418a5b08c207ac7178c63137507ae52d82f90106118414681eb121227c44cb8a0f09e6278c5038adb014e0e1424c8db10606214412341eb9a86294c0418a5b05f2118424084a30936014436381ea894731a44ef446185f20144230448193d6280c4dd89dd0a9a1cec01687d9158618ac31483e9034a415c3c7886f067111866a187cf00ca295c21383d914a6296c24084db1cae07ac5468c670936424452c881e83d70f5c2158427178d020e17c8051051a294c52d8a1d01060f140f5408394a6350c52d848100fe1be404183d70856109c5e3907885f3296c075428d94b603ac68941eb94a6296c50589e7022a2714509872701d6266c1c28e8103d617b450989110cb621443d781530aca0d3c0ea41eb94a627d44e28a5b1426282c075899b070a279c74085ad12223074173862700fe1644292873f0349065639d8a6a81d7350c2db80eb0f9e07aa075c3c50b6e065452984a313c627744f3862501d611ec513913d0f7e1182075cd430b6e191429680eb051a0be2296ca5313ce16dc25189dd0c4a350c3228585051a) (ReplayFast.packedGroup 6 0x15c4dd88fd0fba1f6416880031cc23e9c64a89dd02b2052c46381c719f6273419e8f59134e2644843880f0ea504f603c8a0900ae26ec001802d1406055415e80791412015c4dd88fd13ba0fbc50387090d2604f45028815210e2d843ef873703b104f63368295001e44dc2818fac80f300b4501813d075a015c4dd8157140e200403c8a050cba06d43208677047e269c1058eff0df2119c52d82c0847f0bf43608d00836b20040168a03027a0eb4505823f038206d41e782fd085e0f141c88820879f00b4501813d075a015c1e7407982ae281c400802d140604f41d687bf00ae19b43ac818700f20f3a0abc02d1406015c0ab813d075a0f3a0abc785005a280c09e83ad141608fc1f48415011a055a1f4c02d140604f41d68a0b047e1f621d6cb9d02a90d160c0833485cb07bc2d78654827b00b4501825d141608fc09e8157939a31541d6413d80ae26ec0168a030f7e0974505823f027a269c24d89dd1eb20b9452d89f702ae31e42b8891285cb00b4501805704ba08fc505813d093627745038bcd0f1a281209ec02d14061efc07d824313d61f74172853300a204f46de423f8c4208fc0168a030f7e015c4dd837b07060e144e689a71322090c08990111fd2167a11fc02d1406188412e8a0b00ae08fc3c189eb068a27346df805105ca0f3e24d83ad878a2772172c02d140602341c88243140a40ac172434580ae26ec0168a030c42097450586290c560c041e289dd02f60f9c3728e1104aa06c4557831991c60e9a172c4151742281a11fc02d140618840ee825d141618a431589f7047e28144fb8057137600b450188fd0cba0b9418c89a7139a0c0470887af038e0c4c102806d1532055c0b989ea8633015c4dd802d140623f432e82e5134e0cf407d89dd13d637fc2d38d7c85cb1974105851b0d0a2b945988b61115214a212ec7fd173a1ee4585899c847f18840168a0300ae26ec3df825d141608fc1e289cd13ba02340bd425d8ffa224a11fc05713760c040168a030f7e19b43678a0b078a18ac4ee83e7164a384423784830882168c4f541dd8b4a20944fb408d8f7e19b412188f30dae1ba400f80ef02363f946c5402d811a28241e2802c81071a4434b866508ed00b60468a090d12015c016848d03ba27dc0418a0514b640b450341dd805a115c2d6865b13ba015c4dd88fd1532083410281231032206c18682e50ae5048e32d8a990416115c0918047070a29bc74085a68247196c54c8205041a2d8c22b85ad0942127427a8471088e0a3430085a70aed024e22b85ad0cb6153454c8d83041608341028469094208d4172901a805b00b44fb8093140a27ac32d89dd011a282402b89bb03ba282c24d8d7d0eca33e405381230abe0674503889710021c6423b8bcf00f507763fe87bb17b62f4c3f9412397ee1d9467c80a702462c52016c093140a27ac32d805713762774181808d1412294c52d8a0b140e00b439d85b503ba304c56187d918f608141f383e907d618a437540938126196c0468a0900ae26ec52d8a070e660b1a0eec05713760dec1c1838506322732049c6cf00ae26ec4ee83030d123ebc4fb86cf00ae26ec4ee830311fa157c2b081dd141604e450380930e6616741028779206507763a286630f5e1a3c62b876519f2029c091c6b7220d023602b89bb0e720ba447e8cb1011a282c64a80a71f4e39842ca814b0c5633ec7ae88a50fba27341f081a7063a048c32a854f0f863d644c8812f092601145888c87134d06de1668598832b2d0c377413182760c3a091c5b10a810236658808c82070fb4583408d8272281a02bc3d5141214bc02b8a030262273409c8a0b19f6029c02b8a0307aa282447e808c80af0f3c5028057140e1d640ca87b922861ffc0818fbb12dd015e1ea8a0911761e141e78a050cda0f5450482e90262273447e8569032a29943b587b905fe243c2188b0d068a015c80b8d8b090e27ac4c8821f09d20d5c65b81010c42055441981cb15160ed43d78123134e077412e4195879e2814336868907aa282409889cd1416150c4ee87bf188904c61ea8a09047e06dc50383ad0262090c0ca43ad87aa08fc4068a0b036e281c5048f1d079e281447e89f7056e169458284e50fee27720dbc23f07aa28241e78a050d3206da11fc3d514120d241e78a0511fa0eb42ef8a0b0f32100458b8321023626443b885b1192a200c232862102aa0af411f854702620ada2efc3d51412280c05388fd0bbd04e63dd87ff02723bbc0aa41398ffe1eec78381388e2317a42c082b68e1f33bc50343cf87aa2c7450443ad939a1f0c1c588231416191c36b83e1062a0dc43ed8731075a28145518a03091200aa1d6c9cd1046282c3e1864707c20e2c36b83151dda0eb450183d5079e28221d6c7c3075906563e1838b1046282c32386d707c20c54776878519c21f6c3ee8a05032a0eb624483ac8c8f0e2c18a836c8a670f841ba801f15b20c7429943199322032c4d341f78f861ff44434031940a107c3ec401783ee294c50481f70cea005c4ee80310631005e0fb83fb002d07de0fb8a03002e0f8450583cf14121f743ed8a5b03290f3e47e87dd0c5618a4046cc95063d005e0fb8a0311fa005c504808d1416029c1e789bb0bbf0efc4ee8e6119f2137664a8594811b1eec00b8a09011a13743fc875b0a5f32c450344dd83ee280c00b8a091416)) (q (ReplayFast.packedGroup 6 0xec3ba87bd077a09f2151ccd513f909f6244802b0b3d042e338866f062a0e3c0858fb9058106f63de83bd1d761fe46fe81bc84f329fc4cc422b88ee224444b81ed04560672133c5ad0a9a2a2c2e0865683c732d417c41458ff605145fc41ad8bd62f420c1c6630e8e2ada006c6730891002609c89c105f2002465a89c28013003400480bb878a26d2006c00d078a30b2006c7fd001a09e44df400d97f21ff420087bd0fe214e4398862106921eb43d582ff11d20be437d86df15621a0c0f182a30996133405d83c50b9a26d41888267074209f40ea8183036206b40cc80ff1155002617c87fd11d20fec20087bd001a1fc44df8f5b1c6e1cc469286690f5e1b7c558855d0aca09fc004888d17520a921fdc78511d20be44d983fb001a26fc7ad8e371a4a1ebc2ae8363137a30dc5748a4d1752332c02d82be801b1ff417c8d43001a26e46988a9087f70fec6cf8c2d0ffa2f6c3c282f91eb638dc3d7855d13721a2c1b189b7186e2ea22d1c329070a328c001899882c31afc0b0457b8f8219c41248bb48673090451842db84420b6c19042ed86720bb202dc05d00b50d3e182834e888b121c22245718f5619f2063c7bd018d15ae2ae86b082c315bc0b0440d8f6a1032217c7bf085d15662df861c8a9f16fc32041778b7e05da00bc5e5002d150e2f080168a8343bc00b417182e2005a299c60d002d14be30880168a5b185400b416982d2005a0b7c16f002d14a630780168a37184c00b45178c6e005a270c4e1002d138e319801689a7134c00b44db89c6005a12bc4db002d006e33787bf0036121c44d405b80b6095a111c0070445143e2f5889e8a0320445c3428f86f60a3a222c673088911467688450897f3e9c25f44e98b7e14b2264c7671b5912be1cf8e6c82c305cc0b042538d7e094a254c7c10d7112762ae85f288d31f0c351428d80460a32233c38f0c31058e362816284371b0c10d4465804e14a21fec3fd1a55110e339864e885f19bc6c5415f8ffe057a20ac38b0d0d098e1c6826288270b743f0440b89fe104a203c5eb18690fe63368f0a872b19b489b42df872a0b7a1f7c6171d590f3e3388a2287631efc1d843c7827212a21dec7b90e7d0b6633b82d885bf044c16f436d8bba005a1b5c5e3002d0b7e3e182431f720dac3da80ef090e362c16f859e85eb179c00b42d98d822c3c16ac7b5122d0a6e0899006852f2f1450d429185ea1e82061c0c3019909c633686a4849f0db41c583910935092e138839d00a109164b383fd11c907e62f789c2831b023c32583c70b0d04961168ccb1622148c3aa40f38b6e03cc6ae40c3818a1eda055c15d0b9d02765088e9713a9025607c859e8033285c50d89ff0d5a216a005c40b063a1ef4005809d012a02ac1ba824505aa092c1de8bb1031a0062055c09d0156102c18e800b0a2e0b5416c8291154a04647ff85fb0b1a110c6028711077e1e2c18e87ff174a41bc3c040ab812a0264205831d0016049478682d90a2d027618e800b0816027405587bd052e07e43db40ab81560a6a04ec09d02aa1ef418e840b06ea090c0058017154a02841e78a10813b1ef418e840b06ea002c00b809d0f6e07d414d824f0cde030c1f7906f1df630343c043e98a0a12bc2ac4297a0760a5c1de43cf8e621ef436e41258f7a3d4208bc295080e045a05dc0bb099a132409243ad8c4a17ac5f74363875a0972009c01313e10be6005801685d3170c2f685ce85a338d430f903c85831ed43b442b785f20a0200ac50f002908fe28785010de507be18e8d151b6e0462076cafd01d907760a58f98836b2e2c0a940698cea01a20abc23103be001c277413d864200ec089863d14e101e63d48f0080af0a0c1d34031801220aa016c30703a9005e0168a0300f228240188017140a015c50583630e1d015e03c8a09002e281402b89bb05d200b4501800313ba055c147813c82af01e4504802d1406015c4dd8017192a23f450282070e0e052c00189dd014a33ec09ec9cd067a421c4d340a5814a18a40e3401780f2282400b87c880fb18ac10c87d8802f01e45048e6100ae26ec03c8a0905d200b4501803103ba000c4ee8147141619b409e8a070eb21be437781b5056e005c37883f900fa003c2ff8157192a1b3c47e815302b2052c557888103de071c11484410a262c0475783e107e225bc0e2856b0386082c10280ff04660f2a0f7c057137601e450482e9005a280c018800313ba19b40a3813d140e1d643778a0b030e2d2c4d381d9841638520dac0790f9628220abc0791f4e282209ec079141222bc0168a03027a1efc505862b00f2282402b89bb10063c7464a800313ba23f40a581c70fd2273419e8f59134e203c4c8413d80f2282402b89bb05d200b4501803103ba200c64a8a0b0006277447e87d9027604f467d8f5d139a334c32a8a8b067a054c3c489a7103a2abc6d3880f009104f603c8a09005a280c01881dd141604ec4018c9511fa04f40f7814b0c0619320a3c3fb196d04f65058f1d0af502960a387d8806306d40cc862100f228241748057137623f40018031041604f45058fa70fba38547308c9502b2220476b83f0806306d44d380310c7e282a018c057137601e4504800313ba06d40cc8621005a280c47e8fa71cc232543ec815702921d0401880a5140d06d6310813d141619042898157805a280c3df80791412) (ReplayFast.packedGroup 6 0xd6e381835a843b1efc10e42a5854a161212ec9a904ba26b2152c38f054a1602095c12b16210d6e10486828697196c39e8ab68663189c0e3401393da004c6c143238f063f143bb843e818b03145d842f78f5a0e8c2e6407380ea01cc38f866d078a005a09acdbf1a8204d460a42ef95b614a452b83c507b21f743ed862106da150c27f825718ce16042c483a1096109b622f82ee837314a41f083c50fba18841b68543037242140b341cf8dc21b7c3a584ce838309b413786c500a105c60b482b9192205c2020c1cf05fa1e9c7d580410a0e07040dc836a85c72d2c5f242dd825606c43e6835a8573136c33986ee801b2c4c665846f08e2072c05784db1456003210ac67118e50196244806483a3073c0e8401780b2095c71e801706da06ec10a429999961a44347822f0a29070e3f487d906d21f6a0cfc66d0dde03c612b8fac817f0c8c15840838e861c92032c52b11a50166336876d033d011e02c837b11d200244e28047010601944de8e2f0ea21d3c52d89c31b0e1f243e58cfb0e2a1cb2032c083008e01641bd800902da019427380bf1c55019602c837b1ac205b4032808302e61cc42518b4b13862c745f28606817f03ac05dccb11385020e02c837b0012271451b89b501060f144e1408380b20dec00489c511d205b408f87c90f961f6c3ec8cfb09f618141f686430e2a08a203dc0f100f5011e02c837b017e139c8478d61001227140b6804701061cc47158e2f02e609c423784b4810701641bd81c3138600244e28a370175011e05f908f00b2139c6b0837b001227143f4816d023e09542d28f1d19f606c4043881d154e21d40238299137a38bc3ed86db0696020a14ccd610d862eb484b40bfa11e01641bd8065017e0a4e6b289c2817f00244e28801078a146c05f89b483873594847406580b20dec0b680650c1e070a086c7bf021a18242cd421580220a4c1ca406580b235841bd8009042a01940b98d3e80cb085427380650c0e358402c837b00122714670834b02e6327c4de42739bd626d210ac05906f600242739097042a1be45d480651c55085602c837b03871be40e141d1822225fa0e1c7c9138506ce270836c82a318ac31487d70f1e415c72d879f05d9050e31285ef016104262df80e184ae0db202ccd6100b204244e986c102860f144e380e1212e05444eb82f914b6101c847415181c2425c4e788ed1366029c67c8765034a20640918a5b1395042602c80e1212e26cc1c28d6104aa1e1436386890b5a153408483c5185a271c1b1906d1e3a33e472e81a50362206455380470942127c21c847880b301640a884e70212273c070909711da26cc52b81b30c2e024c84741b3939e038484b816d11da26cc04989cb03d636cc7f6860682a3038484b816d1ac20ddc17e81430c22295c1eb853d0a0a141c5e380430b5a36cc0a8414393aa26cc58e860700061f2c3e489c70bd217bc37c8fad0147095c00b816f076e1d7c379405982da35841bb80590146073c0e8842d083610a40a186770db2339c52e8188814701640b68d610146050c02083e11ac20bf407081b31f56295c37c87c913a906ce6b082fd19ce1cc43b087db20d9050e07090970b5a010c0b684e70a9a04242508a570896115c4e586170285028e07090970b5a010c0b680a309ce1534250844b08ae272c08487cf028716240a18580814710ac4d9880113aa000c58e89c70146181a0a8c53f211d01666b083770c6a016417182fd05ee139c08483d9036608f4338827303fa235c27380e1212e15345e581510c0d06ce2738109078a0f640709097053215343c8905f0cda05463c787311dd5042665889d481c305b46b081510212139c070821520d9053e08881cf0366053c28b81c2842b1a2424688ed0cb6412c52b83c5185a07a41f789ca83d31cec34787af17ee157c2b085210c5608aa0cfc4e10ddd04266b0816d06ee1b14084804d05fa09dc0f48f1681e3042436282fd05ba086c07840e182da3584026837701c20bf436281090ffe085459f827716f207a415c8f7881c30be4198816d033e071427380e10a32272a25ecbcb1b060814106825d894a0afa070c2f90b4a17ac328862101c209744e7419f85f2067c06784bd0072423a25ec4bd0a330fbc52b44bd85f20cc62738cb513a9067e6b083771bc905460b989ce81c3196c0b685b91ac2013424688ed13660ddc2d28f8514be184c0a886570a7a14642a5819f01c20cc42c180630d0a1e1c44b845308ee2c4a0cfc5750af2157422582f9097a32cc83641518b4a05b41bb81c5033e054406785750abe157417c906d089e08ac58a46138b4a19440e28151019e15d42ae8bf70e391846778860f8e46295a306c169002d156e2da8e6f202e120c3c1804f097a141c295855a8bf72cec5e645f386520e0c3bd45e793aa002c4f2436f8f86400c844836e8bcb004433b86a08bc719bc36a401f8486007a2f0c6210a85104e3fe8bf908022e342099010837b00ec0de42918c42145c2df864d0cee14f4148424b85fa092c07b42b785920ada2efc4c706d917762d08dbc8877071c433865d14f613bc21d8e408b8719fc18685768b7f145c27180108a371f4c265c51b14ad128e40086d883cf197413f8205045a079a1fdc60111950e862db87bf0b3e0eac24384a2871f0db486d8016854b37145f590ff0a8509f606984648077))))) (q (q (q (ReplayFast.packedGroup 6 0xa940f985a504e6184c12a82b713a2271c6ff832e854b14a42db82a484cb0f14023802306320eb44e389b3139637fc72e8cf91e3a2cc4132820d15350eb61e283ad0936424476b89b4875b0f140238c2d0632095415bc0231e3a1fa476a81c703622abc02189b5056e276a18cc0eb00490b1e2d2890913e20cbc5988b6110c2115c3008446804f1cec01342b786022cc418987af1e260a2a12cc9a51dc626e211dc66d0f7e1edc487831b09b6121c36685e309660b42012c025078a0f546a88c2d093626d45f689a083871eac11a8efe82cf1efc276408398f607840f440439bbe1b9418483e7063100961ea823b02ce12d412c80831a6618f4310862b0c5218940f981c3008634cc31284b1180a0f3c51b8025058e273a0f9c61d13f9020e12c8167096a0a1c1d6862b0c52020c0e1c04713a628544e089970cba0c0406f87af051e01b4295408382ce09641cf8287075a18a411d848d010607cc71589bf1366205c0d08867038507ce0b3804704b20e7c14383ad0c4208ec2468083096a010c2588025025b1bec5b082b6804b00945064043808e0d74361848303f603fc4af82f5098e07cc021912b132a1dfc09643ad875a274c4e08cf7132d0eb65e689d1132a33dc4df408386ba020c31285eb179a04ec24e84ce84b3059c02383c5185a08ec25783ad0c4218ac265811d04b2139e02384b513a62704507828f0a7d096602384b5079e18a43198259004a28dc4e742598fae09621e7c9e3136a277c39d8024823b0f3c3df8cbf023a257c6a284db05e9132e4fe89cb13b6377c1a689f8875b0f141d6823a895f18941d6ce6d0fb21cc41a0416f8b7e06cc2a1816f0021020e1ae85eb0c4a2c1404d84e70fb2212404143418d86202a11dc3d502ce0eb42de8047078a34cc310823b095e12c431b90b7146e0d02257ce35069a11bc20743ad87aa0eb2224c9db080e27621d6c167075a132c257444589b6111422444af82ce0eb41e285d7095d0d3662a8621069917864d989891392037c76c44af896a16f42f08621095e03744f189b513b6024c4ec45e186da150c4b190b88baf059c1d6807380e6295a1d6c3ad0ba30a1c2c5c25115b50eb62c58ddb132e0eb44c6458b93820eb44db43ab8f7e19b40cb87b7090e0b420b3c1670a32344a0dcc5b1132d059e0b383c5037214a41d585b505490eae0dc8529078a059c2c585b50746161473683ab0bc1162e1f78a9283730f140dc86251a6506e61e2816703720e8e361866d099106e63128e6c82cf095432281eb0cda0f543df87b705fe0f1432585d1037214a40f5866d02ce0e8c28b858b0b7e14242eb8f108c97274c4f183e705dd174602384b51d1a192c4e389b31312089474082ef0ba2091a325c0471d1a1fa476a81c70c4a12d462a89b51316089424c814b0ba308342e843a38b020e8c2c2464587aa0f1469986210c4a190e29481668c83274c17783e7078a278a31fd0590ef503264fe8a15141e278c4e0855d019118f613989c08c6f27f44fc8251158509ce4df8273136507360e685768c6b0ff44d64633937a26cc6988e2f0d222b0c5fb81ab080518c622b8e09039b073406c84208c4f366c08080b68c471dfc70489ee8c3f27ec4dc8287208118764fd825119c1186632e8d7d1d0e279c19e89b08bbf2f3489586210bbd185e1ef85728c2b2b842c2461382f643ac6458bca8c0f07b42e345fd83da171c2fbc627033619422e3c841038e04143d145c5843e29222e0c22d1f5112f64fe88f913f60a8c25e45318b82171c2e2834f05d10a3667e853080f30a3403c833681b71ebc180830720be036c4e745cd8cda0c6c3db43318c460cc21fdc21f085109f61fd827c8b0717ac04dc6250aba2c141ed809b0ae6172c09d8ea9086a1a32170c65b0c362cc429f81b105c209922b0c5a5139514fe32d80a716621ebc295c313038d0b8610682e10059145611182031531026e2fe809a89cf157427345059d6e318a22cc5a513f50cbe22c8b610cba2cc419744ff896e0b6c2df432f861a1ebc18384650aee0cbc82143818ac2157c0a48381111e0c3454c822286b719741ad44e78aea191474e44cf8c9a2c142794403880636ea25bc7c30442044c10f88b90b3d11664308458869b366c05b80ff023e07ea013c7d9004b024c64f865b0c5618a43ed81e9069a0b3418185988047009c01180251efa23a225acadf11d1068642d81a12255127e66189be88f30c1c23287ea860b082c2ae865d1b260c141838b610d0a10fc232445f887e0ef422ccb61029110fe2ae85f71e310de637c8a5d0d061a040bc8378885b3844220442b93be05ec4de41b7835606da214c48311ed106e33687c1096d0fb60e381a50296164422c8d8283c3078411842b796620ada1ecc7af116e2a621dec55d08b2300215ac3530f5e0ad447f82550d990ade5e68ce10e6a18c40d582b6847727244e989d117aa272a0ffc6bb03fd00b6182802c837b0c0c1e68423047500ee3dc81bd077a00ec07787f9090e3f1c2cf42bf840a0afa1ebc5f10f2508ae25e89ec825708ac09543b78e162e5a027c7c315561e0c241856f1ff2046c5e08b7f0a9e04640278d1084db136c13640679b9a019c3db43a39a920e3a1cac0990a9d059e1ca854306da16dc1d58166874319cc26c86ee82e305c40b7875e872b3a2c1b6436b80e203b215bc2b7150d) (q (ReplayFast.packedGroup 6 0x26c406589f50b5a0b7c03f407381d601c600d801f138a28744cd85b100e201cc50c912f0df63a1c03f80fb136101ce00f89c5133601c450083850b62006c1e289e720f23a041c88235020e106c03f4071803e27144cd83850b62006c50e89110ad201c450c90690df63a1c5b08bcb089601fc10286190f5a0362038c01f00360f1403890788037007c50e89c513ae011c00d8a1920d21bec74389b1026601cc830912f02e601fa039ca1908960c0403985a119ae161a039c11f08960c044888073029b167437d8bb3040a2d8418086691b26159429885fc8267007c4e289d7133604cc67b8a008267007c4cd89c50036286450e86fb17660814023906908962d8474389d7060224442b480d9809a01ce2948e76809b16c433482251b2615941e681cb02a622141eb854d08b5006e00f89c513ae0c0402380d9003e006c0759061140201cc50e89c513ae0c040238911078a279c6ff815113ea01344f38dff073a0c0450e89110b7205cc509807f10a20dcc38585910296059c0678b33029a04cc0e280ff0bd21a9c32883690cad059e56e806d0b8504ce026839d023e053409980ff18ce1a9c2a183e50c420b920a8c5a70f5e35c43184073803e27144eb8301008e01cc06ccbed136101ce00f8a1d138a275c180804701d6280483084070aba00e42f589f501b217dc173811f122205cc2e384d71425006e00f801b078a41e200dc01b003e266c2d889c5008e0f144f38e8100e62804083823500fe0476336811d0d86120c3df85170d3d041e500891107be27d42d38a6e80e7006c28c852900e607aa00dc01f1336271402389d71bb6280408389b120f2006c2da83ab1476284a00dc6cd03d6006c3368166820f007c50e82550a3216c411286cf060224444fa81eb0a9a1a2433687bf07ae1edc04186f90e1a052c08385e91baa17dc1738331051a3c82083c1eb0cda39dc6a4900d055d020e2a6830117521e4467e88510985009e71f86ea804b1b5c1b7401f87aa009c012801f010643a48764083804e009400f808304aa0d2416f81068107009c012801f04aa27041a480eb0f860234874811313fa283c4f1896707a2196c2df859b0b3e16e42378cf9014e27c425682051531007e1ea8027003e0f14876401f804e00941a482550106007c083ca150962283c82488131ec63c3c05382cd035610ec0ef86ea803f009c0418a15132e27041c2802501f60b1c00f89fc8107009c4cb89c1070a2424012808d141e01c44fe83c513c63a043b28cf905c101c60468070804f0f54013406785b610141104027804e020c012806709360b7c25880ed8226259c63185bf1b7e041a033c0270106009403390e902a243aa033c027004a020c16f84b100ce278437d8ba913b235a43ec4067810643a401240278106009487480ed004e019c24d412d8226261c0e889670ead019e16f81070c422fdc03389f8820f044c3e18dbd0b3e16e423782a480cf044c4b381070f860e4c5fb87dd0fb20f843988dab04223e7c69e806709b6261c287402781da009404190e911e226d44ed8027025a277c1e78bf6825b19b4089812d0e621db42848c630dae145c80886af172504b63e0856f0d9a3304207402793b623c416f802713bd03b6075808381da05d40768083004a04b440983c51e3a3d8c0e18ca3049a219c0f481a1070a26520e1c0ed06ba020c012812d078a3c3c7b18f1d157e0bbc12681c310ce07a2096c25506ba0d24344833d1e3a04b472e8cf9038e069443381e9038609cc1c288e1132a117c0d041c399f23c7472e81c710ce008c0e18dff1dd20ade197899483d326fc24f81a0838727ec4818c63034104b665189e11f8204b44da408381da020c0bac49b078a18fc84890a31342262c4da81c317e9020e01280ed078a05d4246808d157e09541a48f1d0106328c72e8cf903622abc13982b7070a0c0c4c9865b03d10ade4de8d3103d2078464f4273931e0e144dc4083804a03b478e83c502ea12340468abf04aa0d2415b862b05de39740d88aaf04e6020c181853f1dd2264a041ce2f137a34c40414273931e26e44fc8e8104e50bbe1e789da856f0d7478e808d0fb21f745fb8e2f1c960adc12689930606037c598831316d615dc2b887ae82eb0234152846f0b7a05d416ec7c3197905d604687d917ee05d4717838513250a9658a84ab13f105d604687d90fba2fdc7178e4b056e19e44c940ed878a0a9407690eb093605468488bca81db0954152802505de0f8400f8f0f1026054429485df05ba368a00fc2ef07c2009412186e9003e1ed407781750b2610bc3988c630c8501c60f587c305ba16d46e686d701da11fc0388545151d0a961e2802506920bbc78e8319093642444d0898b06ca10ac89482a517ed0d96012866d0f8224ec6ad848706d61e0c55583650b250dae4d089d90d9a3e1c613431985de0f84012808d03d60b761c887c30b6a0844056836b0a890ade78e8349011a277c64f8bf7059a0a96315859884e739747c2865b1586327c30d824707d61bac3858b84804b0f5401241f38612196c3b287af1e86157c16e402583e6274c1e289e3061200940238f4b138209cc50a82a513fa0b1c62a81730c56139a152c1f30c8109ce1e281f3008e274c4f18309004a03ac4fe8c550c560d3427342658d9a1efc2e641f387aa0f140128047185a008c1328d330c4a) (ReplayFast.packedGroup 6 0x243450f8a110cb62cc45fe80790a7e1ebc428862b1eba2c141868cd30c02052203cc013143e029c3d68303060227944ea90e901be2662036c5a50026059c0b88ad700f205ec5308e6100961ebc0c380fb0f161e6c594856d00d9012e3d48661009506863ac819e82f7004c0b8807902ce05cc0b4cc93133101e60b38175030e05a2025c65f009601e20bac01321960cca0b8c167030e01ea0b4c00516ed01ee00987ad0f56008c0a8807b142d059e009829282a32cc43d78e6114c211e20a2c2870be504ce0318149111a072c22d8b72824705a454a8170822b2cc408340df802616ac1c28b310cb6037c48687af0aee0c1c22981ed10be22447618b1101022f640f041079cc2298488a87ef029103f600989f301d7004c8658ec71531036e14781d9133d032e00189da80db0c047a187af044e01b42af857c819300143e440c789b6178a059c2fd0d822d5a045c013143e26c48438a1880ff18e4340401387aa004a00ac35d006a11aa009c01314b6005203dc8a9065d005600980150191007e314874b0fb10056009807b002a0d740b0846a802b01ec0098139003e0054500807f0bd615740c38616802b01ec0098139002a007c24d808b030e0f14224408b80261e14045858313f5022e02384b5003e022c31287d90e9604ec56d85eb0aba00e41878e9d0b962c1433580b3099a16ca03dc015003e01ec2d282590ac101ee00a8047002604e403d86cf003e1e143e28abf018e275c4e289b11402284c180843f077a303c42884c0818f007c00a8047002604e403d86cf0f0a160c045c9b913961a7460d407b803e01ec03fca19138a26c403f8a0080f71e74631401587aa0f1400a8145003e3f9c03d808b002a05143c2801f0be6031c4888a191362279c08a865d00fe082c5008c130d060d6c2da85b70e0227d44cd82cf1a96364461340c780f6022c1a4801f0be605ec31289a113c2424432e87d91dfe1d343a586d115b60ccc2cc87ad0346174a045c3c5002a296c0a2801f00f63f9c04589b113ce045450090610bd615747608cc50dc610fc52f8de708c9022e367878502f606442c189da80f7032400a40718f8616841ae85dd144e044c1c984811ca9016e09183131035010632d805b0fbe1a0200fc3d5002a296c00a81391002007c307807b008227d4500846b12f6146a020c0150c1e010403888010f3a318c28d407b825a01ea038c015027201c4064808b13ea101c500408b802a007c06480710d9e0e7430781390f0a022c143862518c61f7439883e104a208441d08a56811711ac2c1401f802a007c038c2fd0d8a2004038401f802a04e400f89c51402266c1c280df0115007e2de8041002a04e4063801f01b6032c14389fb13f2094455140db90021f0c1c883c512b616fc2cd859712c60db417a852d18cd032e0208c05157e032c4db89b3137a370c7a18cfb0531032e0208c05002a200428d86f906f23d0c2f0401f818e010400a8139003e1412063c01510021c6428d8041002a1c6409c80c70722295c3128c630fba1cc41f083a10421007e00f83d11379007e2ae83d1003d031e2e8855d018e032c20389b6818f34c432d801e8083005452d80150d820bf4400804100e32c6452b4041802a1b041b182fd018a011c0208a01050e272c1a689da8083005417e86c1018a01c41b18801018e183c30884a30a4e1cc433b804118c6271450c83c113ad031e23582fd0d82031403880c70193200406440c78aba031c06581ad136d032e1568ddb13110326307851a818f197431140c587220b7c0288b5480e320043ac87190db100763d78d711152073200dc28b029603441068336802b0f54009c0cb00361ff40388015018e004c00482f90826031406485f306ba2afc00e855d0bd62dac21f82b6818b1ef4209863b192e295c79e850d0b1203f46bb80c48197006c0fb8014803f27e47fa8992802b006c004801305f201c40658015135a285403f801f13f901fe2d28304803f283c6c7863a802b006c038807f0c761eec00f85a1002a295a00fc0130196006c0048071157e01fc31d86f90ad2301417c868307663bfc10682051356007c12e40138036004c5fc87bd0ffa10043f8853906c607dc5a0877d0536074c7fe401380360be4009800913a60c040388a0f0cb6036c54889fc81b7004c00d800913a601c450780cb142a242417c863b078a1be44f1865b06021ebc33481e70fda159457481ed03ca036621283a88197032c00d4013802601c403fc01b00120be455f80cb01b215842d285ad08b20c0430f89db13f20a8c334807f10b5036600d80cb180a002417c801d0aba22a406d401d93f20a8c25e801d1751032e3fe80738f762f6c5e981551339004e00d807104aa004c529863b07de0aec395401380360be45298c05078a30b43d78563157e18ec37c8569001201cc2ea85ad21b227244f6801300ff12945b081e7035d01ce00d82f9157e18ec37c80090ffa01cc3dd801e80e715a41158d98803f00243fe82f917522f2400f407186c6006a00fc047096a153460e8ba91b621e442f882c5078a130c6168a7680370f5400f89c5143a006c038807300fe28648348e8707be04b44d8407f803e01c400d807f21d241e203fc01f143a01cc500801b00e2271403f891101260234509407f825a27d2039c0710036007c50e89c500e6286432e86fb1dfe))) (q (ReplayFast.packedGroup 6 0x15a405d8a1b12123d2c4d6820b210e39847d38c951c2a28540a4815902a6230443a888900fa384c0d286290fb21cc40cf86f91bde328424b806c8177126c01e80190176032c3e440db83421c6c7d640cb8f7e1be4002866d034242443db82ff066502ee009849b000e00f400c89af2196279405d87811bde1eac245844b18f206840678a950a5e162205dc01313ca1be4199830113aa43a4408807b13e63dc4049c013121a0c0401689d510e643a44cc80451a960aa4709407b8d7e16d4264878315562b8403d829080db0114114405b8b6a01b201ec013007a016c50f8a1d078e00140098c0d143d01b6009818709921e0c55580e715c216142c386770a9e142c2aa855907ba1e8202dc05b003239840178003007a001c036890913c60cf460685ef0c4a3e9c4e980050276052c5b883a3038e27c42d6844e80ff061c35e85b515561e2c570807b8bd21612036c2fd0d8201b460680798df200141a8875909fa365c138406d830e028202dc013143600f400d89d500320a3c5b8830100da1b04486862518c6315439887bf07620854057805b13e616b46d8807b00f217c41a2865080f70834764407988a205ac0a481c7109a108428f815d0d060814174405b8026189450d86c1000e123410d805b09922044279865900fd01b601e80190026286c37c801b13aa189418082fd0d82243463187310f422dc429e805b13e616b46d8864d066617c410685250981016e00980070436204432685e90d7a2aac2da8614807b006401e8013143e26c48438a19143a244402d818713e9016e73d8e61005e054c1058078807b00f46068013007a00648658ec8807b0064344803d0046016c38a8713005e036c0a5806d133e2dc40e38abb0c5a17bc22786530b6216ba036c715005e1c4c0ac887510c601a61058ed70095016e00990cb1836275201ec34900321a24011803d005e1bfc38a87130006056444088c70c4a2b6c03e8aee8097082c70a82eb04b60d3c11b403d80260d2401e849b13ca189456d813b061e43a4408403d8026432c4d780230f821be427d804b09362794199862518c62b6c3d6830702761cc402d8a17098219b4034800f05521bbc7d6825b09aa136410f8011007a09aa02dc625003e1b440bf404b830a0cea00cc019002602ea00cc013003a00644e289c30f92004c4e089b313861a2437c80050dfe1d640cf89b5185a00a61f38ed50859007600989c30f96004c0fc40198026270c65889c10032006e02d80c48033004c4e089c31fce1f2400989c30df200143ac819f03f21f2a003c013000e006400d89ff107e0be42f780d68037001c00c80fd00360074023804b05f215742fa8ec1157e3984014404b80260e142f98a25025a037a00dc013000e03f400c890d1436284404989f30036011c2f98385025a266200dc0131436243400d82f9019500660098689003226e44ff80eb002600644ff89b9000e27f447c8c210c0617bc30282f90006280473085d91e3a052c30f82870f1a272c06d8cfb038d0066009800701fa006402580470be60cf400185d880970064003801d81fa169402540198026001c07e8019008e17cc1c282df1331006600980071436243407e801b05f2006200dcb310b4a15742f580390ae600a42538ec704c10066009800701fa2cc42d28a1b121a2f5c78e801913aa0c0467d87e9038e0c4c6b888a9003a1ebc356801b00d90066009800701fa2f5c2d2801901f605d484d878d00f503f600989c3129e2702075c38306f6000c7e040cb80262afc1b08a1b143e284463d87db03b61f6432d8f8517fa06ac29083ed080637fc2cc40198032012c0018ff321d2435200cc013000e00644f9808d01d501b600989d513320c040b987af21963b1a02dc39100d9001e009805b137227fc00189db028a016c00389e9002627fc4dc8e61192a23e47d381530006276c143869d00f33dc4016833280b701e40238377000e059c2f9805b0196037e1c2846b14c2000c55f85ff022a3c142d389d921d22632065c0b30196014202dc01300f2001c0238167070a17cc1bb89990196004c508865b13e60e144cc890d215643a4102832b13ca016c3d740cb84860b641ff810e80f304e4009800708d6059c065807908ae008c0258a1f1422196c5fe83d90f5a169c29f86011609032e003846b02ce012c009800708d6059c4868a1f13e6101c07e8b310d8203144ea8cfb069a2794065811f01be2f4452f844f0abe181a06fc0130f7e24342f48601065e285c1fc816e8197004c4ea830102d1031617e86c10189001e009800701be26e44ff85f3050e032a06fc007008e059c2f981070272037a083c16306b9037e003804702ce17cc1c280df020e058c4cd4107800e0ddc02381670be601b41c285ff022a04b44c988e10cb62c1453081070f5e08146f18e6117fa029c12f41158bfe0cb448940df8026058c4cc406d85aa163a003c06d1372001c06f81391401037e009835d13fe23e406f89f90006398464a8191014e16545b890e91395037e0b0835c800f01b424687850272280400989ff137232547d388f91cc2052c4388153155e20740a4800313b60a1c4d2869d1c2a384c175804904b609a421086850266001c21c8301046e029c2ca862b08b901b60b3848d00da169403cc13900f2012e73080df15ae012c08a40df8f561eb40a840798026) (q (ReplayFast.packedGroup 6 0x7e1c881170422007c0084031841608045598269086e072a011c021001e2afc00c8c95138a39843f3862b19f21f644da8ec500261f9c67d87cb136617a40fc816f02460ee2010c019001e284c0038569001e26f401089011f4e398464a8149108e052c461887110be05ac00189df0f0a01a44d4802300620a3c4e7839107ea43a4108899308623abc2b340319cc224047d38c950296230c0188b1d00f900c673089011f4e32540b580030296230c0a48847004638fc42f887100d208cc43d88410f5a02942208b0307e20d5c05c81050b622c040908334804718946318c1f0aca17bc09d87530a3e08640554021801e26f4480878500063e9c64a8e6113be052c0a48153118600844d4802300621ebc32c8c050842048c021862101e20bd2021c7d91b921cc405784db0dee0bd414a85be80632404180802d139e10c41c883f50421008e3128c1f0bde01f41ed40219f4e398464a814b118621c442f881b0292082c843804b1c26385456e807d06021ebc21080d1045216b4024401980261e1400780070ad2270c5088a1f0cb6186c5fe801900c21eb44288057073e008401189d51daa064c0ce80871c7e2284435828100861b3c0188d83086e159c05a83348063004c32d861b17fa1eb476a819d117e064c71f883d10a2243438b805f1c6213d419a80b5147a00c42d8843d1a1a193458981210fae1a9a021c013143e285c83f82c3087a13ba011c01300862842010c0130f5a214412a8bfd0cb6186c664862515b6008c7ae8cfb034e27541c890e90f861fd44cc8811043e04bc24c8cd30caa2c44249802080af004c50880610f5a21445fe865b0c36279467c808710d6020c4ea90d10dca2a8c11680568107004c508865b0c362ff467c819300c209543c28569069201b436780231c7e12b4237843d182a159c75789988047158c011406d8026284430d81b1155e06744508a1720fe33240ab8b9e80c3004c508865b1afa1ebc4f2830113aa010e1c883f50f8608445f487f515d6087c08d8c7b00221cc483f801f8886112c1e48a2a8033004c50f800f14222ff432d861b13861e140038569135e432c3c0849b20c62acc37c8333003e00647d6853301450066009890d09f20ccc18387ad0c4a2b6c0bf8435003211ca011c0130cb624340ce81b1117e00b43d78851079a08140938a96803f004c50b8a11181e1c04559890d058610cc04984728033004c4f280930665003e00c82f9003e32d4009801f0046006400482f9000e15a40308255008619b40078667007627cc4ea85ad0602013423784890a9237740418cb70be22a12026c66d0f72241c1da821f02aa2f82007c0130d9e0be437c870b0e1a00ec4ea804d0ac60d3c0de800f13c901361808eab0f5d010e00982550f0a0be4837848b142e40fc341804316c208143d6804d133205cc16f89f313aa16b40a640618026007c3c280190f72002400389af21963a1c50b866d0ed601843c08def0f56112c63c80cf0fc6275403686cd1e62036a036caab0b8a10a2030c013001226bc7438a170ed619b43c287b90df21bc43f184610d6a10a436640438026010a00fc01f0032002417c80030272278c2f78c0d0f161be4007c00f02aa051a021c7af1afa0c042f3401f8032004c09c8a1a8033007c00c801311cd006600f8cb10026001c036801f0f0a006403d80bb074627cc56a801304aa3c74486808d13aa0c043f48ed5010e218c43a804313ca03ac3c882ed00ba018404140eb8df21c340cf82ed1f1d02ee009801f00da01ec33687850032432c84d80bb0d9a1efc06d801321d23b5c4ea40db802627cc4d782791612140205dc013003e426c036807b000e09b42da819680f7004c3c28a17207e06a48958bcd19c20b2428e84eb03561042036c01f196a004c00f87850032001c4868c631d1a189439891130e86285c0368255068227cc60e8a8b0be217b47ae81a50b22023404189d480db004c33686250f0a1a244d7909b1b9201b44f98c1d15aa2a2c2f88f5d03fd01b63df87831556013c0df83950dcd00f60098cc3142d007e0098019007a007c50f8a1d122201b44fa80031cc232544f3807b0d820f1c1d28a191a5a275c32e82071e4a113418087af029207f4102824b0396087c05c83ca80f7287406d808a80db007c50e803d000e123406f8013003e244450e8a1f007a00640038569136241e41058e61192a39ec0a988890176328200fc06d007a006400f807b01d6242434480031cc23e9c64a87c713c6052c2f4833d13a633ec14780a5088228541f0816f0ede0a5478840eb92121be400287150e2602344e9830119e6000c0a489e319f60a3c0cf81a50e623c6a03dc0070d820bf406f80790f91007e0098019007a01b412a80071436006c4ea807b01be27cc009828f19f61a2407589e501b6004c2458a170d061a045b0801f040a113422a81c710ca219c14081ce81d70f9c3728af5061613da06fc6c10d7a1e0c2418aab01ce0ce42df407b80261be401e806d0032286c00d89d500f6004c1478cfb0df21efc1808a1b0d82243412a868901be27940d08a17003e0ccc04381fd040a218c1258233048208f41e583530b7e03fc1f0859f090e23147eb40df851e0f9c57a8441016e06945b087011d02052203dc013000e086c408807a8197136c37b40bb8df20684002406d802600f400c8689000e) (ReplayFast.packedGroup 6 0x3a004c00300760022006cb1f11f10026004849b001a011c2f991170c7d00260098003001a011c046907c8007000c0048055001701141c2800c8013000c004816d00190026001808300960034004800302c61ef41c88be9001610040b381551f99012e009804b0169020e31f800c8097004c0a28003001a0e1487940038006012c02a85f3001901f687480828097000c0258d610019012e00f90e900260514001849b069243b4839873b15861f641f083550c5604dc15e85988007000c003c0470019000e0018401051240240034003802605140258003137a004c4e088e921d20c944da40038026012c00190e902b9012e0098145026603b4020401380260034023801b0be600240068013008e006c2f9863f0936445a009c013001a057c023401d88f611fc36b82888027012c00e800d000e004c31f80470f860ddc1c2899b1326058c18e816f07ea059c3fa8289043e2e7c4ca86730ebe137c1e18c808097001c0068047069201f447489c500aa26f473080a701de26d406f804b137d03be64a8cf90fcd01f60038013001a0e1402287c902c6012c0024013801a011c3e18377022636fc8748135182a14d436b8e5301de03cc0b885bf00fa004a0b8c04712ce09142f989b482df1024248416984824192098c6250bde04c456d40df9546315c0db8b9e80b7016c06f4167863a1f0c46d83fd2111004e009855882c7004c2d1416180260a5a0aec01321f1055e0098810813b004c04e400b8026002a0a8c01309d10536009872e828f004c18b414580262f5a09dc013035104ce0098360825f004c1cd412d80262902093c0131449048e0098a748243004c56a4117802615aa08ac0130d59043e00988fa820b004c37e40fd80261b22078c013031103ae009848a81af004c06b40db8026076a068c0130bb102fe00990448177004c85540b98026412a05ac0131a7d02be009883e815b004c43b40ab8026176a052c01320fd028e009903e8127004c867408b802641ba042c01321a1020e009906280fb004c81c407380260f72034c013127d0186009890c80bf004c50b40578026275202ac0131385011600989988087004c4ff40418026286a018c013142100b60098a1e804f004c4f94023802626ba010c01313c9006638a8388801b004c007800d05f2006450885ef184204e4507401980320084007800d0012001c009856905f200b43678a1b1f0a2afc32d802700be008c4f283030f5e1c9c020402d8026286c7c28abf0cb641bc1cd903f142e12943418ba9057d008e00982f91f0a196c367802313aa0c041b98ed70f5e1c9c1028565079a07b444e8331066a17c402f818102fa194c71c82e8804f004c50d8f85157e196c17c80310d9e009c18187af0aca010c2a5870b094a00b2021c3030e4e196c3d78f8500830d3c0de40318026286c55f865b20de0e6c2528eff00821a42013c01313ca3e1432d82f90d9e008c4ea830106e61ebc2b280270a961c2c016ceff08a23d543c840278602196c0a98159079a21ac10285c0804701cc3dd842703de2baa010c00d003f2ae417c401982720036009800f001a2d1c009800d17ae003c5fe865b0c3634fc00c8f4514361f643ed81db0c5606940ce886f112e007c1cf859906022fc43d786db220d007e009800f001a2f5c32d861b17fa001c2b48d3f00323d143ec862b0326318c34887db20c643e412a806107ce009a00cc01317ae2ff432d861b157e361c0018e61192a3af487c87e716e2412c3158f0f063a1f7455f90e90f8643cc0dc88b308ba386c2f485ef008a18d40b7400d801e001c00c80210046010c7d38c950006279c7308abf005a003401889b10092275c1fa87c3063a007c5a88a19043e1d2463d404999fa08bc2fc40318cb6082c46a400d8026196c3d78e61192a3e9c03188a102b2231c440886b02a622240a480030ad200343648a191a5a1a0c606843708b608140c18326801b196c3d7883b13ce1e142b486cf050a00c44d8801f13ae00341f083f706a61a9c289822d01721d5467281d4801b00341f983530d4e08b405c83cd03aa048c02b8431017d00363678aa70cb61e140cc80850ebe1d545b3868f199610f423b83cd039600340578a9509b614bc306401f87ea1f0c46d811b0ebe007a016c30113ae0fd417f8abf0cb6054c0ac814b005a231c21882891362022c10588d508621f0c02481c708ea2c44589821f0e620dd45b3811880931b3c3e18785033202143af875516ce17e408c8f4e8087000c32d8e61001e2afc00385691b0e186c5fe8c950fce054c0ac806302d605243158f5d19f620ec5578aa710d622843ec87dd18ae0a1439883e10346010c018804900aa38fc0258231000a2c446c1843d08ee123c2d6865480ab158c2f784d10b9d012e02b8fac809327844e38049134100c63d68c79006228f2024c7c307220844056843109a201242f785ce8093004c33982fd0572136c68a80550e36062437b8d3d1a2e3b3a021c007001e2afc32d8e610006361c30d8bfd192a1f9c3158f5d19f61f741f08153154e2abc3c287af05fe00b42188049008609540f08b1108de11c476181dd1b06195400285a100d22a3c616404385fe001c3ee83e1157e1e14021804b00d3048c15880578a661c6c051404b800a3bfc3ca40498bde1bd2021c153005a0bfc6168c8b1caa3dc44c585b108b9)))) (q (q (ReplayFast.packedGroup 6 0x4ac02c801f0cda1efc0a586f90f8e17a409e80030f7e00fc06f901d0475052e001801f0f7e04ac02c866d01c6052c17840e5800619b4072414b85f21114205846c81c7000c0718a92827b413406382f08257042c00f411d8eb20b8a014c3090051030e00187bf0eb219b43608983042a37b41d88fd7121e35142a080c28217000c3df87590cda01a468d87d5085e0ec426d86c108c22a0a050c17302390246001838d083501a625c800280b3007c02c803b05f2120c03480a105f219b43b58907181a1184394406985f21b0c6ab80a080b33b2c034805920f901fe00180911526134c23185510a66144202ccab900fe007c08580590cda007c1ae806915ee051406887bf09062c943cd89cb13a62c1422784e48217000c00f866d04da0392071c66d00ea14cc00b4059803e2ae4012c00307160c5402c8024809f2aac08d8509009d01fe001807f006902f62718cda80ff15bc00f4069827201fc00f8005030e007c3c5810f01260d343cd400580061afc18a838b0af601a43e0818701f6001460680c1197e138c20a409d96ee263a03fc07f003d01a600183150216094a019cff90d79007e05e803300d2007c010804502ae010417c80e3008615742f580390ae60b9c069800305f2010c2ae803100c202740a8862f08a6208c0f6821f112211dc58840e38062010403082f90cb6038c02b809d061215942b1812b004e04841a583b704ce0f5c0e484c50e1a2014130412b80ae010403082f9091a16d409685810bd20b9c2fb812a825b0a8400140e3800600c418a87bd0802208c58b821f18f62c440978cab08de34542c68a8e803f007c0194069825a008401982f900d2010c2ae85a50bd615cc17c855d022a038c04e4069800603d41cc80bd025a00cc09e901d0b6e405c0a0844b1a92142c0518f8b0ee201a209ec00301ea0e6403580350f7a10044118efb148e213c202412d825a000c01980bd027a0e640814149904604d458b413d8006038c01a4135800603d45ad8efa825b02f4019812585f217bc79c80d6821332d44f84103800603d42db901d202e05042f4850b0f163e2c3b8812c81df054401340e3827a000a05ec13900650296476841913a5020600190d90b622e8c4c54063800614cc12b838f05560d1a024c3e10dae1f7431081b2806700cc04081028067000c0408033002a020401980a5142628040a2891113ce275c32d8b830f0a32547d383091cc2018c0a480490f5e2324092830c814b020401980a513be273c4fc8e610bfe325467d8fa7089e0c240b140a580662ad473080ef017902060198081004200c401680430eca029c67c81b1154e071c1e885a50cb601843e181090e62029409980bb004603b428a86f9152a0c4c49381791ae2052a05dc003071600c427f865b00861f0c18a83fd05fa16fc05d81350b2e1be42de86831b062d8c36281fd1d8628d413740bb84aa00c432d834908de007434a84ad004e075c05d4081801e020455f803302b2284c50089e720c226c40878e5f0cb6445464a816b070220f431787af0aea15cc188827d01c505660408abf006602f47308047015a27e43c28b770b4a17fc64a844f1f4e2e0c2c186f9000a091c59580ed80060e2c3e18315057211a433a86ef0de213840f886d7049d020600187c3062a0ff40198abf01da284c5008145021e1e1417e8c9517061f1c3c586f90032230c0408f39026b000c3e184ff0b7e165c2cf85bd02361b143af869b0021020632d846f003a1a3c04089f514861d52076cabf006602f407680af015a2ddc64a8cf9014e1d9400c81c681db000c3c28033017a2afc3e1831507fa0e34730804713f22ddc2d285ff1f4e32545c186f9000a160c22782470b7e1f6c39882b904221b5c0d984e1015638a206ec4e10a7502f604987ca816b0104076807a806702d408180bd157e04d40198a1313ae26c468f865b06123e9c64a8e5f17e2299c0a58523084900ce55f8e61008e273c06e8fa7192a33e41848e110c5200ca09acabf13be271c4f389a11cbe33ec05384dc820701840188021005a015c042865b0612040c57a8aa319f21b9404380b7077621ac21c83a71d2a1a1205ec0b5026a2ae405e41538a663ab205ec0b50192003c55f82550ad21b3c0af8a1313ae196c1848fa7192a39843d7816b02a605640a48e3f10b221ac1078685087220cc05e8fe082bf2afc367815e82c73844581415f9cc21f2c3e484fb0e123254077815901ba273c4638629061238443a98a36826f000c80e8533152504d64ef88f1138e279c079c65b1cc2186c67d84dc816b1f0c05a8031004200b432d8bfd01e600b4018810901be0292084c003062a31ec3ed821f07c2093a079c02d004233e41a4825500da000c01687c3062a2a4c1e983fd01da318c56d873102660f8454a83a1051103b62998108816b02d43e1806f01d9019e0018067148d01be55f806f01bf000c18a80de81db000c18a89df13ce26840b289e101bf373468a808f1df502d655c808380aa01f60018abf0f860c5454983fd0a6616fc070806f963a28340238a1880ab000c3e1831515260ff458e85330b7e03844f0404b8fca000a023ce6101dd004e00185b50f860c541fe801d0b7e165a007c3290005002e20086e880130fac037400799fa3c82001c0070012015400580030076002400182df00f900260018009008e) (q (ReplayFast.packedGroup 6 0x2a54049400f801e2afc509810f13ae0f7c500865b1cc23d0c2bc9115036901be001801f006a002455f811f006e001c02786210c5201bc03d8731097e1f6a03dc00300e319d40338257152501be0348c2306d901a626d89630129019e17a836d031e320202ec6730afe0252027c0b118aa0412025c09909c6138417a81b30156063c54a8fbe806f000c00f800700020ddc09b847d009601440648abf006e1ecc68d804f0e621f6402cc7db0c5212fa027c003121e136c3da82fd1a7a032c37782b304720b5c38d80f10f2e09d201bc00307a62a4c54a8062803f2ae400f800700020ddc01b804e80ab138c657404f80061f0c18a806f009e138c064875d09c203b40d982f5031e2a52027c4150dae00ec42780c0806f000c00f87c305b60884089860b08ce02f42df81f503e2167c4b185370dee032200fc01f00060c5454980750f860ff401d85ef0f1600dc3ae804d89aa3efa024c0030b6e16ea00fc0030002007c18a87c307fa00ec17e83770b7e020c01e85bd0b2e166c242821102320d9c10981c0807b000c18a87c307fa16fc01d82210226167c29b8a9300ea19240648039847e038200fc003062a1f0c1fe803b05fa1b1400f85ef0f1600dc01c403b80061f0c8448414807315543ae87a08053000c2da8a930aae118c04f401f8006007418a87c307fa16fc2cf811b00221554064875d01b900260048003002a168402585bb1a2500260038029003e16c40148039091a00ec4c9899b11c2261431285ef0cb62ff4754800915b606740d882f7112e1ebc11183cc8077000c01480670642044c3058a711bae418201cc003062a01c40a98a928053000c3e18d1308d6044c3058dbf0a6a2ce200fc0030b421b1400e81071526155c23184ba800f277c47889e7000e03cc4e3400780061f0c18a8349000e00041bb813101921edc68d867308d2046410883fd00aa1054024875d09c202ac549871b1f7d001e04081908003000c000803d004e00e40208021003e00a401d805706120be4030800700461b3418d804d0f5215742b28563076e010c532805f011602fc051835b0406112c0f68423202e01141ac873701b1013679b87ae800f007c0008029007200f401380210076015c184825500820be402787af0242099c003819b009a017c04580bf0b3a1e440d282a71bf10136001804d203e2992027c0030cb203ac5e1901f009900f600080390042007c014803b00ae0c2401e800305f2000400f8035008a013c2ae8043025a156a027c4830042015c18487b905f201843d7862f0cb203ac32f876b08520bcc10f8461098e2d3c57d86f101fe04041f1814d0a062a84145807700860cc414f815a807b0be436183231aae010c675805e807304e4014c0010052010401c802d0042018400f8e5d007a015c04283091bd6315451b86e51b363b5457a87310326021c0d8884d10c621ac02787bf056a17241e681df075d013e18483a703be0a0c02e8e50807b00040168029008200e4034803d003e000c18a8059011a1b3201cc001005201040168021003e00e402b8deb146e1b9403f805e807301ec0008029008200b4010801f009e010c2ae809b0122008c0218e5d1d1a002401c81c68137010402f80eb02760d7c67040398aba01842b7803902ae011431285eb1266034c2a3828b04120982027c01f00f600040148041005a17ec027805e80f700040148041005a008400f807b00d2015c51b86e500ff1cc41fd4069800200a4020802d00f601a400f40298002008400f802900fe009c0a88043004e16a408a802d018a000c1c5802701ae03fc089811b008a01442de80b30046048c63680cf08de10342f284e31c6901fe000802900861e140168021003e01fc2ae85a50c4a17ac04d8adb0cba0bdc3d7407f805a01fc062c34d00ad01fe00186bf0716042407d80d715c21032014c001005a008400f807f004e031456d80290006003c0168af50fb61e14030868919f2042c02f80eb1a4a107c3a68683089611542268855010e06740e3901710c6228402281cf04f609fc24a820f03da1e943138236818b000c1f08085028e1ba43e0838b0c8e2b6412480ff026a24ac0678122805300043c2802d0042007c34480c500ae02141848a3700521b4c1d340c5800601fc00f838b016f031405b40d78f8209142df80d680ff000c000802d003e01fc37c803f021a2b6c0198084821b000c00085690f0a008400f868919f2043402b8035010a0c240148d9b008a2bd46c98e111a4a040421b81930acd0436001838b016d01fe000802d0042007c03f86250066315402b407f805a01fc02b8b3b18a901fe001838b00fe02de20b80b681271f2c0498105146e0f9c184873116910426001838b062a2954254836e81af000c1c583150f7e0dc456c859f07fe34e205bc67b0005029600187bf0d820e5c80b901d0b6e03d4285810d02823e2c898854e80030004064405980061efc336838b0af612a456c836f014a0462000c003003e000408e805904c902963b683b08003016408e812b000204242f7840701ad0006001801f011a0e5c3df8059023a19b40008bc3020608743ea82ff090e013409f82d08003047400f808d02561b3c00f8689028a2c8c052813d1b3602dc0008418823b04ac01b801f0eb2016408e80030f7e19b410e84b90de21f54230842e827b00a44e9412b8006) (ReplayFast.packedGroup 5 0x15a008c0030002001400d8021000e0ddc01682fd0d8200a40288079205605a413b802f0b7a002401b8011008a40f480f8032808b35140738704806f122471a8f950b7d00ce2de8d1303f640f42df84871fae045c0dd8b2c805f000c19f8003007e0bf436087bf152600bc35487b6805f000c01783b10f42023c0c6850707d21622017c7630aa61e82014c0050036001c17e86c100b600040c3818b0043015c1bf80448037000c003800500d6006c00a8021078e03f450c83df1a49008600186c100020ddc01680290f7e0084017890e80531efc088860901f219dc6874021800601ac08f800106ee00b412a87bf0052008402b80850086009c08a8adb0fba030c310862b00be167c51b841f08de20646fa402d800608f4425402980060bf403586c100f200a43df800106ee00b433b801118a60fe412080f7042e107414e8f10805b1efc016802f890e33341d8402d800603a40668c0d0a8100a600186c10f7e025c3b1848914aa019416983b104e2234c3da87a101f203a406684e300e605da00dc00300d6029409b4005800e0004014801b000a00b44f3800f1402044c79c80d6800b001c0008377003600bc00f8007000200a41bb802f000a16f455c803307c23fa416e87dc8067000c18a87c106de191c56c805504920462002c001000e00a4002402f80060c543e08e5318fa088408983e10fba18847e8402980060ddc01980b6803f008c1c38044803b2c7406f90d71355001e003801d004e00c4000801f008a0e1c011865b06fe015c0168021014e2ff467c819d00da225c0148151017500a600180070002007c022837f00ae0e1c01180310cb600b45fe802119f201b418a8377152601d438d87c300c60ff4631803b0e62013200ec0070062000400f8045070e008c32d837f00ae00b40108bfd014e33e40ce806d112e007402183d1017500760038001003e01141bf8057070e008c00e8028803f001c01680210062007c02b8085023e00b403080a715b61f74315813703e6010a00fc007000600c4016832107c22b6c27f400f93620e1c4cd400993960dfc4c740078002002400f802f1aa2047c2788143000600bc00f80011aa200d40048abf0d960ddc01b811f000e3254007804f0c42032402c873100961ec403383d304ae01dc54a82fb0329012e001804b00e201a402e8066806f000c02985b71efe405c1e9814f0bd214cc6a48f8b00ee1e2c3af82b2805f000c00f8009000e0004037811f006a00dc0178f390092162c007406f88fa325467c807b06fe273c476806e80f733e464a899311c201be053831e806f03240018009003e00dc08f8035192a003c03787b107a6))) (q (q (ReplayFast.packedGroup 4 0x3e0038001009200146a8800f00221f0400e801e8023007c87983870251001e0088007000a0004009802101922ae400a80090bfe30841a14015800600fc0714013800600140098011028a095408f8049002a034400b80850086009c08a8041024233e457a8e5d0dda128200bc0050026001c0248011157241f400c8ecb04ae01d433680170dde17a439880a8803311b406380e48027000c0088007000a000401a80211572028483e40118006001c0028145062a3f647fd83e10fb61cc47f4802a800f00140008007002202e41bf81268023001c009800502ba000c02886c704c6051400883150f860ff401d85bf003216f402a80d48033000c18a87c307fa0514549807d0169004e0018005028a2afc008815d19f2123418a834904aa1f0c1fe803b0a26004c05780ad0eca06740e388970032010409980db0cb6327c76187d10d09006664a801916ed00463128ab902c1001e0038005023e05140ae80b907ce1f7456d86290c5604dc0578abf03e602b2003c003062a00140a2800106ee394c1f087db02662ae401e40058006000400280110036354401a800706ee0b0408f84f11fde1efc0118015009e2ae431080c90eb2019c26d82f08047000c000801b06ee354416080f50b6e407480b83d3028217a46a4867719021e2a00dc02306fa) (ReplayFast.packedGroup 3 0x2cbc411821f0f7a1004355815500763f340078031025e31ea007c003000a0c5435587bd080200ec0aa8fcd001a2cbc17c85ef0595003600180890009001e4cb8387135900160028007001e00040a2800d003e35440088ab920fa009437c809d16ee0e1c4d2400d8006047c007800501a20514003800106ee004c366846b002a006c55c907d009e003431080590e62005c05682c10f7e1ad423080391525005e0238144802b000c002800f0026001c366814500020ddc18a87c31ca60f843ee87db0c421cc400a82c11fd21aca00ac003000a12dc0564013800600140a2800106ee00d418a8e530226182c1f08af914e1)) (q (ReplayFast.packedGroup 2 0x22400d400b80160034008400b80060024002800b006a00041bb81390205002e0a4800280130004009800b000a0be4010800f001217d461081390685004e001806b001e001417c80ef001a003c008c1250009003e0058001001a01241a18001001600840f18004801b04e4002400b8006001418a800b001a) (ReplayFast.packedGroup 1 0x41df800280030004004800b000a007c17c85ef02723084003400b8006002400280010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2388822 : (runProg 6 (evenMask 217) (s2388822,get4 s2388822 0) p2388822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h50 h52 h58 h59 h60 h61 h64 h94 h96 h105 h107 h114 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u94 Z1481 94)
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2388822 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z3305 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z4122,Z847,Z847⟩,(R u96 Z1567 96),(R u48 Z2342 48)⟩,⟨⟨(R u7 Z294 7),Z3611,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1025 u5 5),Z1778,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z477,Z3927,Z477,Z477⟩,(R u57 Z1220 57),(R u70 Z1940 70),(R u50 Z2759 50)⟩,⟨⟨(R u6 Z644 6),Z4013,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R (R Z2164 u105 105) u122 122),Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3372,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z900,(R u96 Z1621 96),Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3670,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1060 6),(R (R Z1825 u52 52) u164 164),Z2627⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,(R u121 Z1258 121),(R u7 Z1976 7),Z2788⟩,⟨⟨(R u7 Z697 7),Z4034,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1439,Z2223,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z931,(R u65 Z1673 65),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3818,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1849,Z2680⟩,⟨⟨Z564,Z3969,Z564,Z564⟩,(R u94 Z1301 94),(R u48 Z2016 48),Z2814⟩,⟨⟨(R u71 Z732 71),Z4059,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 (R u94 Z1509 94) 96),Z2277,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3501,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z977 u52 52) u148 148),Z1724,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z440,Z3903,Z440,Z440⟩,Z1158,Z1892,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z609,Z3987,Z609,Z609⟩,Z1356,(R u57 Z2074 57),Z2837⟩,⟨⟨(R u1 Z806 1),Z4085,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,(R (R Z2325 u105 105) u125 125),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u50 Z858 50),Z4138,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1572,Z2348⟩,⟨⟨(R u71 Z301 71),Z3635,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1034,(R u107 Z1789 107),Z2594⟩,⟨⟨Z501,Z3931,Z501,Z501⟩,(R u57 Z1229 57),(R u70 Z1947 70),(R u50 Z2764 50)⟩,⟨⟨(R u70 Z661 70),Z4017,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1396 u32 32),(R (R Z2168 u105 105) u122 122),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3378,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z907,(R u96 (R u94 Z1627 94) 96),(R u48 Z2390 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3697,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1073 6),Z1833,Z2633⟩,⟨⟨(R Z548 u140 140),Z3949,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1269,(R u71 Z1991 71),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z704 7),Z4042,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R (R Z1451 u30 30) u61 61) u157 157),(R u60 Z2237 60),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z163,Z3443,Z163,Z163⟩,Z939,(R Z1687 u105 105),(R u48 Z2444 48)⟩,⟨⟨(R u65 Z408 65),Z3825,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),Z1860,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z575,Z3975,Z575,Z575⟩,Z1322,Z2023,Z2819⟩,⟨⟨(R u48 Z746 48),Z4065,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u94 Z1513 94),Z2289,(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3521,(R u70 Z273 70),(R u70 Z273 70)⟩,Z986,(R Z1743 u114 114),(R u57 Z2505 57)⟩,⟨⟨Z450,Z3907,Z450,Z450⟩,(R Z1184 u32 32),Z1905,Z2732⟩,⟨⟨Z616,Z3993,Z616,Z616⟩,Z1368,Z2117,Z2841⟩,⟨⟨(R u65 Z821 65),Z4102,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,Z2329,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z4156,Z872,Z872⟩,Z1578,Z2362⟩,⟨⟨(R u71 Z309 71),Z3644,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1041,Z1803,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u107 Z507 107),Z3937,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1235 57),Z1952,Z2768⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4023,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R u96 Z1406 96),(R u107 Z2213 107),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,Z919,Z1640,(R Z2408 u43 43)⟩,⟨⟨(R u1 Z370 1),Z3749,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u94 (R u70 Z1091 70) 94),Z1837,Z2640⟩,⟨⟨(R Z553 u140 140),Z3955,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1283,(R u71 Z1999 71),Z2806⟩,⟨⟨(R u71 Z717 71),Z4047,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 Z1457 94),(R u60 (R u48 Z2242 48) 60),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z189,Z3470,Z189,Z189⟩,Z948,(R u50 Z1699 50),(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z424,Z3895,Z424,Z424⟩,(R u7 Z1130 7),(R Z1875 u5 5),Z2703⟩,⟨⟨Z579,Z3979,Z579,Z579⟩,Z1339,Z2038,Z2824⟩,⟨⟨(R u96 Z777 96),Z4072,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 (R u94 Z1518 94) 96),(R (R Z2301 u61 61) u173 173),(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1000,Z1749,(R u121 Z2529 121)⟩,⟨⟨Z459,Z3911,Z459,Z459⟩,(R u96 Z1194 96),(R u6 Z1918 6),(R Z2748 u125 125)⟩,⟨⟨Z625,Z4003,Z625,Z625⟩,Z1372,Z2135,Z2846⟩,⟨⟨(R u65 Z830 65),Z4109,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1555 u32 32),(R u48 Z2333 48),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z894 u114 114),Z4161,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 (R u94 Z1615 94) 96),Z2374⟩,⟨⟨(R u71 Z313 71),Z3661,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1051 u69 69),(R (R Z1820 u52 52) u164 164),Z2623⟩,⟨⟨(R u107 Z516 107),Z3941,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1251 121),(R u7 Z1967 7),Z2781⟩,⟨⟨Z686,Z4030,Z686,Z686⟩,(R u96 Z1413 96),(R u107 (R Z2218 u105 105) 107),Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z925,(R u1 Z1650 1),Z2422⟩,⟨⟨(R u1 Z383 1),Z3811,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),Z1845,Z2644⟩,⟨⟨Z558,Z3961,Z558,Z558⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),(R u71 Z2004 71),Z2810⟩,⟨⟨(R u71 Z726 71),Z4052,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u107 Z2258 107),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3491,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z972 u148 148),(R u50 Z1710 50),Z2488⟩,⟨⟨Z431,Z3899,Z431,Z431⟩,(R u71 Z1152 71),Z1884,Z2712⟩,⟨⟨Z596,Z3983,Z596,Z596⟩,(R (R Z1347 u59 59) u155 155),(R Z2059 u112 112),Z2833⟩,⟨⟨(R u1 Z798 1),Z4078,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 (R u94 Z1523 94) 96),Z2311,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3585,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1004,(R Z1772 u43 43),(R u50 Z2547 50)⟩,⟨⟨Z468,Z3917,Z468,Z468⟩,Z1202,(R u6 Z1924 6),Z2753⟩,⟨⟨Z633,Z4007,Z633,Z633⟩,Z1377,(R (R Z2143 u58 58) u170 170),Z2853⟩,⟨⟨(R u65 Z837 65),Z4117,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1563 96),Z2337,(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3311 u112 112) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z849 50),Z4134,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1569 96),(R u48 Z2343 48)⟩,⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1027 u5 5),(R u107 Z1780 107),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z480,Z3928,Z480,Z480⟩,(R u57 Z1223 57),(R u70 Z1941 70),(R u50 Z2760 50)⟩,⟨⟨(R u6 Z648 6),Z4014,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1390 60),(R Z2165 u105 105),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3373,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z902,(R u96 Z1622 96),(R u48 Z2384 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3689,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1063 6),Z1828,Z2629⟩,⟨⟨Z532,Z3946,Z532,Z532⟩,(R u121 Z1260 121),(R u7 Z1977 7),Z2793⟩,⟨⟨(R u7 Z700 7),Z4036,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,(R u48 Z2234 48),Z2909⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,Z933,(R u65 Z1676 65),(R u48 Z2436 48)⟩,⟨⟨(R u65 Z399 65),Z3820,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1850,Z2683⟩,⟨⟨Z568,Z3970,Z568,Z568⟩,Z1303,Z2017,Z2815⟩,⟨⟨Z735,Z4061,Z735,Z735⟩,(R u96 (R u94 Z1510 94) 96),Z2278,(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3505,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z978,Z1730,(R u57 Z2499 57)⟩,⟨⟨Z442,Z3904,Z442,Z442⟩,Z1163,Z1895,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z610,Z3988,Z610,Z610⟩,Z1360,(R u57 Z2081 57),Z2838⟩,⟨⟨(R u1 Z809 1),Z4086,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1545,(R Z2326 u125 125),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z860 50),Z4139,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1573,Z2354⟩,⟨⟨(R u71 Z302 71),Z3639,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1035,Z1795,Z2607⟩,⟨⟨Z503,Z3932,Z503,Z503⟩,(R u57 Z1231 57),(R u70 Z1949 70),(R u50 Z2765 50)⟩,⟨⟨(R u70 Z664 70),Z4018,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1402 96),(R u107 Z2201 107),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z911,(R u96 (R u94 Z1628 94) 96),(R u48 Z2392 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3703,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1076 6),Z1834,Z2636⟩,⟨⟨(R Z550 u140 140),Z3950,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1271,(R u71 Z1993 71),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z706 7),Z4043,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R (R Z1452 u30 30) u61 61) u157 157),(R u60 Z2239 60),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z164,Z3445,Z164,Z164⟩,Z942,Z1693,(R u48 Z2450 48)⟩,⟨⟨(R u65 Z411 65),Z3854,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),Z1866,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z576,Z3976,Z576,Z576⟩,Z1327,(R u48 Z2025 48),Z2820⟩,⟨⟨(R u48 Z752 48),Z4066,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u94 Z1514 94),(R (R Z2297 u61 61) u173 173),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3524,(R u70 Z274 70),(R u70 Z274 70)⟩,Z992,(R Z1744 u114 114),(R u57 Z2506 57)⟩,⟨⟨Z451,Z3908,Z451,Z451⟩,(R Z1187 u32 32),(R u6 Z1912 6),Z2738⟩,⟨⟨Z618,Z3994,Z618,Z618⟩,Z1369,Z2122,Z2843⟩,⟨⟨(R u65 Z824 65),Z4104,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R u48 Z2330 48),Z3256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z4157,Z873,Z873⟩,Z1579,Z2363⟩,⟨⟨(R u71 Z310 71),Z3645,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1043,Z1806,(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R u107 Z510 107),Z3938,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1237,Z1958,(R u50 Z2770 50)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4026,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u96 Z1407 96),(R u107 Z2214 107),Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z921,(R u1 Z1644 1),(R u107 Z2419 107)⟩,⟨⟨(R u1 Z373 1),Z3752,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1839,Z2641⟩,⟨⟨Z554,Z3956,Z554,Z554⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),(R u71 Z2000 71),Z2807⟩,⟨⟨(R u71 Z720 71),Z4048,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u94 Z1459 94),(R u60 Z2243 60),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z190,Z3472,Z190,Z190⟩,Z950,(R u50 Z1701 50),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z425,Z3896,Z425,Z425⟩,(R u71 Z1144 71),Z1880,Z2704⟩,⟨⟨Z580,Z3980,Z580,Z580⟩,(R (R Z1344 u59 59) u155 155),Z2040,Z2829⟩,⟨⟨(R Z787 u112 112),Z4073,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 (R u94 Z1519 94) 96),(R (R Z2302 u61 61) u173 173),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3547,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1001,Z1752,(R u121 Z2531 121)⟩,⟨⟨Z460,Z3912,Z460,Z460⟩,Z1196,(R u6 Z1920 6),(R Z2750 u125 125)⟩,⟨⟨(R Z627 u69 69),Z4004,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1373,(R (R Z2138 u58 58) u170 170),Z2847⟩,⟨⟨(R u65 Z832 65),Z4111,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1558 u32 32),Z2334,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z896 u114 114),Z4163,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 (R u94 Z1616 94) 96),(R Z2377 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3663,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1053 u69 69),(R Z1821 u164 164),Z2624⟩,⟨⟨(R u107 Z519 107),Z3942,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1252 121),(R u7 Z1968 7),Z2782⟩,⟨⟨(R u7 Z691 7),Z4031,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R u107 (R Z2219 u105 105) 107),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,(R u1 Z1653 1),Z2424⟩,⟨⟨(R u1 Z385 1),Z3813,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u94 (R u70 Z1103 70) 94),Z1846,Z2645⟩,⟨⟨Z560,Z3962,Z560,Z560⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),Z2005,Z2811⟩,⟨⟨(R u71 Z727 71),Z4054,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,Z2264,(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3495,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R Z973 u52 52) u148 148),Z1715,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z433,Z3900,Z433,Z433⟩,(R u71 Z1153 71),Z1886,Z2713⟩,⟨⟨Z599,Z3984,Z599,Z599⟩,(R (R Z1348 u59 59) u155 155),(R Z2061 u112 112),Z2834⟩,⟨⟨(R u1 Z800 1),Z4079,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u94 Z1525 94),Z2317,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3608,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1013,(R u107 Z1774 107),(R u50 Z2548 50)⟩,⟨⟨Z469,Z3918,Z469,Z469⟩,(R u96 Z1204 96),(R u6 Z1925 6),(R u50 Z2754 50)⟩,⟨⟨(R u6 Z635 6),Z4008,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u60 Z1379 60),Z2154,Z2854⟩,⟨⟨Z840,Z4118,Z840,Z840⟩,(R u96 Z1564 96),Z2339,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z854 50),Z4135,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1570 96),(R u48 Z2345 48)⟩,⟨⟨(R u7 Z296 7),Z3632,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1028 u5 5),(R u107 Z1783 107),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z496 u43 43),Z3929,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2761⟩,⟨⟨(R u6 Z651 6),Z4015,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u60 Z1391 60),(R (R Z2166 u105 105) u122 122),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3375,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z903,(R u96 Z1623 96),(R u48 Z2385 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3690,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),Z1830,Z2630⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,(R u121 Z1261 121),(R u7 Z1978 7),Z2794⟩,⟨⟨(R u7 Z701 7),Z4037,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1442,(R u60 (R u48 Z2235 48) 60),Z2910⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,Z935,(R u65 Z1679 65),(R u48 Z2437 48)⟩,⟨⟨(R u65 Z402 65),Z3823,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1120 7),Z1851,Z2692⟩,⟨⟨Z569,Z3971,Z569,Z569⟩,(R u94 Z1307 94),(R u48 Z2019 48),Z2817⟩,⟨⟨Z739,Z4062,Z739,Z739⟩,(R u96 (R u94 Z1511 94) 96),Z2281,Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3517,(R u70 Z271 70),(R u70 Z271 70)⟩,Z980,Z1741,(R u57 Z2502 57)⟩,⟨⟨Z443,Z3905,Z443,Z443⟩,Z1170,(R Z1900 u69 69),Z2727⟩,⟨⟨Z612,Z3991,Z612,Z612⟩,Z1362,(R u57 Z2083 57),Z2839⟩,⟨⟨(R u1 Z811 1),Z4088,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1546,(R (R Z2327 u105 105) u125 125),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z863 50),Z4153,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1575,Z2360⟩,⟨⟨(R u71 Z303 71),Z3641,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1037,Z1799,Z2613⟩,⟨⟨(R u107 Z504 107),Z3935,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1232 57),(R u70 Z1950 70),(R u50 Z2766 50)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z4020,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1403,(R u107 Z2203 107),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z913,(R u96 (R u94 Z1629 94) 96),Z2396⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3706,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),Z1835,Z2638⟩,⟨⟨(R Z551 u140 140),Z3951,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1272,(R u71 Z1994 71),(R Z2804 u114 114)⟩,⟨⟨(R Z709 u143 143),Z4044,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R (R Z1453 u30 30) u61 61) u157 157),(R u60 (R u48 Z2240 48) 60),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z187,Z3446,Z187,Z187⟩,Z945,(R u50 Z1696 50),(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨(R Z417 u105 105),Z3866,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1127 7),Z1869,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z577,Z3977,Z577,Z577⟩,Z1333,(R u48 Z2028 48),Z2821⟩,⟨⟨(R Z760 u32 32),Z4068,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u94 Z1516 94),(R (R Z2299 u61 61) u173 173),Z3198⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3525,(R u70 Z275 70),(R u70 Z275 70)⟩,Z998,(R Z1745 u114 114),(R u121 Z2525 121)⟩,⟨⟨Z454,Z3909,Z454,Z454⟩,(R Z1189 u32 32),(R u6 Z1914 6),Z2745⟩,⟨⟨Z619,Z3997,Z619,Z619⟩,Z1370,Z2124,Z2844⟩,⟨⟨(R u65 Z826 65),Z4107,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1552,(R u48 Z2331 48),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z4158,Z876,Z876⟩,Z1586,Z2365⟩,⟨⟨(R u71 Z311 71),Z3647,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1045,Z1812,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z512,Z3939,Z512,Z512⟩,(R u121 Z1246 121),(R u7 Z1962 7),(R u50 Z2771 50)⟩,⟨⟨(R u70 Z677 70),Z4027,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,(R u107 Z2216 107),Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z923,(R u1 Z1647 1),(R u107 Z2420 107)⟩,⟨⟨(R u1 Z377 1),Z3756,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u94 (R u70 Z1097 70) 94),Z1841,Z2642⟩,⟨⟨Z555,Z3957,Z555,Z555⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),(R u71 Z2002 71),Z2808⟩,⟨⟨(R u71 Z721 71),Z4049,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 Z1460 94),(R u107 Z2251 107),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3488,(R u6 Z255 6),(R u6 Z255 6)⟩,Z951,(R u50 Z1705 50),(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z427,Z3897,Z427,Z427⟩,(R u71 Z1148 71),Z1881,Z2706⟩,⟨⟨Z587,Z3981,Z587,Z587⟩,(R (R Z1345 u59 59) u155 155),Z2043,Z2830⟩,⟨⟨Z792,Z4075,Z792,Z792⟩,(R u96 (R u94 Z1520 94) 96),Z2304,Z3211⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1002,Z1758,(R u121 Z2532 121)⟩,⟨⟨Z463,Z3915,Z463,Z463⟩,(R u96 Z1198 96),(R u6 Z1921 6),(R Z2751 u125 125)⟩,⟨⟨(R Z628 u69 69),Z4005,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1374,(R (R Z2140 u58 58) u170 170),Z2849⟩,⟨⟨(R u65 Z834 65),Z4112,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1561 96),Z2335,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z897 u114 114),Z4164,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 (R u94 Z1617 94) 96),(R Z2379 u112 112)⟩,⟨⟨Z315,Z3665,Z315,Z315⟩,(R Z1055 u69 69),(R (R Z1823 u52 52) u164 164),Z2625⟩,⟨⟨Z521,Z3943,Z521,Z521⟩,(R u121 Z1255 121),(R u7 Z1973 7),Z2783⟩,⟨⟨(R u7 Z694 7),Z4032,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1418 96),(R u107 (R Z2220 u105 105) 107),Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z928,(R u1 Z1655 1),(R u107 Z2425 107)⟩,⟨⟨(R u1 Z386 1),Z3816,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,Z1847,Z2646⟩,⟨⟨Z562,Z3967,Z562,Z562⟩,(R u94 Z1296 94),Z2011,Z2812⟩,⟨⟨(R u71 Z729 71),Z4057,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),(R (R Z2275 u112 112) u124 124),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3498,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z975 u52 52) u148 148),Z1720,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z434,Z3901,Z434,Z434⟩,(R u71 Z1155 71),Z1889,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z601 u5 5),Z3985,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1351,(R u57 Z2070 57),Z2835⟩,⟨⟨(R u1 Z802 1),Z4081,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u94 Z1526 94),(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3609,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1019,Z1775,(R u50 Z2551 50)⟩,⟨⟨Z472,Z3921,Z472,Z472⟩,(R u96 Z1207 96),(R u70 Z1935 70),Z2755⟩,⟨⟨(R u6 Z638 6),Z4011,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u60 Z1384 60),Z2156,Z2855⟩,⟨⟨Z845,Z4119,Z845,Z845⟩,(R u96 Z1565 96),(R u48 Z2340 48),(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3318,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z4136,Z856,Z856⟩,Z1571,Z2346⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3633,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1032,(R u107 Z1786 107),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z500 u43 43),Z3930,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u57 Z1226 57),(R u70 Z1946 70),Z2762⟩,⟨⟨(R (R Z656 u30 30) u142 142),Z4016,(R (R Z656 u30 30) u142 142),(R (R Z656 u30 30) u142 142)⟩,(R u60 Z1395 60),(R (R Z2167 u105 105) u122 122),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3376,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z905,(R u96 (R u94 Z1626 94) 96),(R u48 Z2386 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3696,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),Z1831,Z2632⟩,⟨⟨Z544,Z3948,Z544,Z544⟩,Z1263,(R u71 Z1988 71),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z703 7),Z4039,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R (R Z1450 u30 30) u61 61) u157 157),(R u48 Z2236 48),Z2911⟩⟩,⟨⟨⟨Z162,Z3441,Z162,Z162⟩,Z937,(R u65 Z1682 65),(R u48 Z2439 48)⟩,⟨⟨(R u65 Z405 65),Z3824,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1852,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z574,Z3972,Z574,Z574⟩,(R Z1319 u122 122),(R u48 Z2022 48),Z2818⟩,⟨⟨(R u48 Z743 48),Z4063,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u94 Z1512 94),Z2283,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3519,(R u70 Z272 70),(R u70 Z272 70)⟩,Z984,(R Z1742 u114 114),(R u57 Z2503 57)⟩,⟨⟨Z446,Z3906,Z446,Z446⟩,Z1176,(R Z1901 u69 69),Z2729⟩,⟨⟨Z613,Z3992,Z613,Z613⟩,Z1365,(R Z2086 u43 43),Z2840⟩,⟨⟨(R Z814 u145 145),Z4089,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1547,(R (R Z2328 u105 105) u125 125),Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z4154,Z866,Z866⟩,Z1576,Z2361⟩,⟨⟨(R u71 Z308 71),Z3642,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1039,Z1800,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z506,Z3936,Z506,Z506⟩,(R u57 Z1234 57),(R u70 Z1951 70),Z2767⟩,⟨⟨(R u70 Z668 70),Z4021,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R u107 Z2206 107),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z916,(R u96 Z1638 96),Z2398⟩,⟨⟨Z368,Z3742,Z368,Z368⟩,(R u70 Z1089 70),Z1836,Z2639⟩,⟨⟨(R Z552 u140 140),Z3952,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1277,(R u71 Z1997 71),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z714 71),Z4046,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1454 u61 61) u157 157),(R u48 Z2241 48),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z188,Z3469,Z188,Z188⟩,Z947,Z1698,(R (R u48 Z2457 48) u176 176)⟩,⟨⟨Z421,Z3868,Z421,Z421⟩,(R u7 Z1129 7),(R Z1874 u5 5),Z2700⟩,⟨⟨Z578,Z3978,Z578,Z578⟩,Z1336,Z2034,Z2823⟩,⟨⟨(R u96 Z771 96),Z4071,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u94 Z1517 94),(R (R Z2300 u61 61) u173 173),(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3545,(R u70 Z276 70),(R u70 Z276 70)⟩,Z999,Z1746,(R u121 Z2528 121)⟩,⟨⟨Z457,Z3910,Z457,Z457⟩,Z1193,(R u6 Z1915 6),(R Z2747 u125 125)⟩,⟨⟨Z622,Z3998,Z622,Z622⟩,Z1371,Z2126,Z2845⟩,⟨⟨(R u65 Z828 65),Z4108,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1553,(R u48 Z2332 48),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4160,Z882,Z882⟩,(R u96 (R u94 Z1614 94) 96),Z2372⟩,⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1048,Z1814,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u107 Z513 107),Z3940,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2777⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4028,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R u96 Z1412 96),(R u107 (R Z2217 u105 105) 107),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z924,(R u1 Z1649 1),(R u107 Z2421 107)⟩,⟨⟨(R u1 Z379 1),Z3810,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u94 (R u70 Z1100 70) 94),Z1842,Z2643⟩,⟨⟨Z556,Z3958,Z556,Z556⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2003 71),Z2809⟩,⟨⟨(R u71 Z723 71),Z4051,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 Z1462 94),(R u107 Z2253 107),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3489,(R u6 Z256 6),(R u6 Z256 6)⟩,Z952,(R u50 Z1707 50),(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z428,Z3898,Z428,Z428⟩,(R u71 Z1150 71),Z1883,Z2707⟩,⟨⟨Z590,Z3982,Z590,Z590⟩,(R (R Z1346 u59 59) u155 155),Z2049,Z2832⟩,⟨⟨(R u1 Z795 1),Z4076,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 (R u94 Z1522 94) 96),Z2306,Z3231⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3559,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1003,(R Z1768 u43 43),(R Z2537 u114 114)⟩,⟨⟨Z466,Z3916,Z466,Z466⟩,(R u96 Z1200 96),(R u6 Z1923 6),(R Z2752 u125 125)⟩,⟨⟨(R Z630 u69 69),Z4006,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R (R Z2141 u58 58) u170 170),Z2850⟩,⟨⟨(R u65 Z835 65),Z4114,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1562 96),Z2336,Z3262⟩⟩⟩,⟨⟨⟨⟨Z35,Z3359,Z35,Z35⟩,⟨Z898,Z4167,Z898,Z898⟩,(R u96 Z1620 96),(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3668,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1057,(R (R Z1824 u52 52) u164 164),Z2626⟩,⟨⟨Z527,Z3944,Z527,Z527⟩,(R u121 Z1257 121),(R u7 Z1974 7),Z2787⟩,⟨⟨(R u7 Z695 7),Z4033,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R u107 (R Z2222 u105 105) 107),Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z929,(R u65 Z1670 65),(R u107 Z2427 107)⟩,⟨⟨(R Z391 u137 137),Z3817,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1113 7),Z1848,Z2679⟩,⟨⟨Z563,Z3968,Z563,Z563⟩,(R u94 Z1300 94),(R u48 Z2013 48),Z2813⟩,⟨⟨(R u71 Z730 71),Z4058,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 (R u94 Z1508 94) 96),Z2276,(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3500,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z976 u52 52) u148 148),Z1721,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z437,Z3902,Z437,Z437⟩,(R u71 Z1156 71),Z1890,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z602 u5 5),Z3986,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1353,(R u57 Z2072 57),Z2836⟩,⟨⟨(R u1 Z804 1),Z4084,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u94 Z1532 94),(R Z2324 u105 105),Z3242⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3610,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1022,(R u107 Z1777 107),(R u50 Z2560 50)⟩,⟨⟨Z474,Z3922,Z474,Z474⟩,Z1216,(R u70 Z1938 70),(R u50 Z2758 50)⟩,⟨⟨(R u6 Z642 6),Z4012,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u60 Z1385 60),Z2161,Z2856⟩,⟨⟨Z846,Z4121,Z846,Z846⟩,(R u96 Z1566 96),(R u48 Z2341 48),(R u96 Z3299 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2388822 ok2388822)
