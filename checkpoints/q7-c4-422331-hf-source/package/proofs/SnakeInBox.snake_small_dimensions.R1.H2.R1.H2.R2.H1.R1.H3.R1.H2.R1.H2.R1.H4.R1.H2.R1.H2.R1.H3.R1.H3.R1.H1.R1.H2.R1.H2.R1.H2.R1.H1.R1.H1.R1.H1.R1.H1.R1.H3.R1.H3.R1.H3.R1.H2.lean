import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (lf 129205167038635) (lf 14966972619) (lf 139654017433774)) (node (node (lf 1433745) (lf 16912449543) (lf 1433745) (lf 1433745)) (lf 4228177943) (lf 136903762043033) (lf 140203773386943)) (node (node (lf 10330573015638421454868) (lf 138550948364346) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4228259873) (lf 1144036915530023070) (lf 3195173)) (node (lf 12819095707) (lf 128106595147973) (lf 13355929156955920744490) (lf 3408215))) (node (node (node (lf 873787397950718084) (lf 1187973) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 6107619411) (lf 16712130775)) (node (node (lf 1450129) (lf 14630469649) (lf 1450129) (lf 1450129)) (lf 105015911211163) (lf 122610379350219) (lf 3260675)) (node (node (lf 10404224882845128286226) (lf 128657491050586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 13624713411) (lf 7181475939) (lf 3391797)) (node (lf 2617548835) (lf 58829979607107) (lf 8389501035) (lf 3490145))) (node (node (node (lf 1368199) (lf 15301910628) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 48934106587159) (lf 141303956054201)) (node (node (lf 29138736029715) (lf 117657945423896) (lf 29138736029715) (lf 29138736029715)) (lf 4094074925) (lf 8389369885) (lf 3195149)) (node (lf 1946378261) (lf 15369609413) (lf 1603340847750594628) (lf 3309885)) (node (lf 55528894308389) (lf 7315497035) (lf 139104127639781) (lf 3391851))) (node (node (node (lf 9887797121271134814212) (lf 12080021511) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 417827) (lf 1777753) (lf 17181941996)) (node (node (lf 47830836387863) (lf 17046683688) (lf 47830836387863) (lf 47830836387863)) (lf 8523341871) (lf 8523604055) (lf 3375385)) (node (lf 2214846491) (lf 927851487757353094) (lf 196819964149830) (lf 3342663)) (node (lf 22542605918217) (lf 15906611405) (lf 7449960495) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 16040845519) (lf 7315529777)) (node (node (lf 1695879) (lf 10200743953) (lf 1695879) (lf 1695879)) (lf 170428463366166) (lf 136903761928345) (lf 1153061708313116862)) (node (node (lf 101715094462613) (lf 125357748158536) (lf 101715094462613) (lf 101715094462613)) (lf 175926021586976) (lf 6376103969) (lf 3408169)) (node (lf 14966841503) (lf 128107668906181) (lf 130307900334251) (lf 3539287))) (node (node (node (lf 303109) (lf 1089576) (lf 303109) (lf 303109)) (lf 1433647) (lf 6107586579) (lf 3080313)) (node (node (lf 1812111379) (lf 15704342545) (lf 1812111379) (lf 1812111379)) (lf 104466155389082) (lf 122060556427466) (lf 3416479)) (node (node (lf 102814874558611) (lf 128658162139236) (lf 102814874558611) (lf 102814874558611)) (lf 15235375299) (lf 811075) (lf 3522869)) (node (lf 3422871587) (lf 120410282221763) (lf 59930565189709) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 16644087928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719401) (lf 12617996333166656897094) (lf 1153058410315055288)) (node (node (lf 10182836931262867980292) (lf 136349643374616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8389107741) (lf 14832853149) (lf 3326221)) (node (lf 6241394717) (lf 4899528771) (lf 130307766132963) (lf 3440961)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 139104127639725) (lf 3285391))) (node (node (node (lf 1286277) (lf 13422362631) (lf 1286277) (lf 1286277)) (lf 33538661834789) (lf 66526426882121) (lf 2089087)) (node (node (lf 5838725143) (lf 119858847760436) (lf 5838725143) (lf 5838725143)) (lf 8523341871) (lf 52232909938767) (lf 3490073)) (node (lf 2080595991) (lf 1646665) (lf 1612349146315407398) (lf 3457353)) (node (lf 1333091880732508168) (lf 5436465223) (lf 8523735119) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 5436465225) (lf 202317387923504)) (node (node (lf 927837191354318982) (lf 12080021521) (lf 927837191354318982) (lf 927837191354318982)) (lf 16644513972) (lf 52233044189259) (lf 17249059064)) (node (node (lf 7969714099905612644488) (lf 139651399532616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 5033730115) (lf 6241787937) (lf 3522857)) (node (lf 270367) (lf 7969930299079227113608) (lf 129207851638955) (lf 3490139))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (lf 7449485359) (lf 14564237461) (lf 141303956300009)) (node (node (lf 3422740499) (lf 16912449553) (lf 3422740499) (lf 3422740499)) (lf 4094124077) (lf 122060489179290) (lf 3547567)) (node (node (lf 120407194820755) (lf 136355146301546) (lf 120407194820755) (lf 120407194820755)) (lf 55530505150531) (lf 15369789635) (lf 3473719)) (node (lf 87650737709102135901454371) (lf 129206509461699) (lf 8389501029) (lf 3539301))) (node (node (node (lf 7379382255801213173892) (lf 17046741118) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 401453) (lf 12617996332616565440534) (lf 68726792364093)) (node (node (lf 12147925139) (lf 12482723880) (lf 12147925139) (lf 12147925139)) (lf 1564735) (lf 16980353181) (lf 3326223)) (node (lf 10805813403) (lf 5302181955) (lf 1062977070778040516) (lf 3547567)) (node (lf 3154452519) (lf 13758980293) (lf 1135037413930598572) (lf 3457393))) (node (node (node (lf 1679533) (lf 14630469639) (lf 1679533) (lf 1679533)) (lf 1387137825643986964) (lf 5973286937) (lf 141304358953199)) (node (node (lf 118208171532435) (lf 138550545711156) (lf 118208171532435) (lf 118208171532435)) (lf 105015844126878) (lf 122610245099727) (lf 3244315)) (node (lf 6375596055) (lf 48933166964745) (lf 15638233288) (lf 3195211)) (node (lf 58827831861283) (lf 7449731147) (lf 7449960495) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 1089543) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 663629) (lf 203416228479026)) (node (node (lf 401425) (lf 13422362641) (lf 401425) (lf 401425)) (lf 33539064487963) (lf 12765570287955625001034) (lf 3195139)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 5570617411) (lf 1585318751787155488) (lf 3260715)) (node (lf 270361) (lf 8560262142083443753096) (lf 1062978719843958954) (lf 3375457))) (node (node (node (lf 319495) (lf 14362386518) (lf 319495) (lf 319495)) (lf 4228243495) (lf 14497120404) (lf 136905775456441)) (node (node (lf 10403094675) (lf 10200875032) (lf 10403094675) (lf 10403094675)) (lf 33539064504349) (lf 6241869853) (lf 3227913)) (node (node (lf 981871590655615122) (lf 139654620758136) (lf 981871590655615122) (lf 981871590655615122)) (lf 13758931139) (lf 1053967672365564066) (lf 3391803)) (node (lf 55528088969251) (lf 1053955576194228418) (lf 8389500973) (lf 3457383))) (node (node (node (lf 630801) (lf 10200743943) (lf 630801) (lf 630801)) (lf 3959857203) (lf 999917878962077846) (lf 1711436585126035516)) (node (node (lf 6641530511650192507012) (lf 15301640232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8523341883) (lf 6376087631) (lf 3227925)) (node (lf 14832378013) (lf 113812943986883) (lf 129757943210180) (lf 3342661)) (node (lf 319523) (lf 14832771277) (lf 1957999) (lf 3359091))) (node (node (node (lf 647185) (lf 15704342535) (lf 647185) (lf 647185)) (lf 12349513876) (lf 16711885015) (lf 141304358756543)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 139650795946142) (lf 140202699612319) (lf 3391779)) (node (lf 10805829783) (lf 12101424440460528091144) (lf 59930565173291) (lf 3162451)) (node (lf 102816082665643) (lf 14027448523) (lf 140203773485231) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (lf 102816082649251) (lf 16040714443) (lf 7449976913)) (node (node (lf 1695889) (lf 16912539772) (lf 1695889) (lf 1695889)) (lf 170428463464486) (lf 16711885001) (lf 1153061708850118878)) (node (node (lf 10330573015638421454856) (lf 139650460008506) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4094042145) (lf 1144036915261587614) (lf 3227941)) (node (lf 14966579355) (lf 128107668906183) (lf 131407546245323) (lf 3424599))) (node (node (node (lf 1089541) (lf 10200743941) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 5839151171) (lf 17114783959)) (node (node (lf 1712273) (lf 14630920282) (lf 1712273) (lf 1712273)) (lf 104466155389082) (lf 122610379350171) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 136354072559706) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 15235326147) (lf 6778806339) (lf 3424565)) (node (lf 2885984291) (lf 12175256455500821782594) (lf 7315742797) (lf 3514795))) (node (node (node (lf 1630343) (lf 15704342533) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 52232641470535) (lf 136904835801273)) (node (node (lf 29139004465171) (lf 119856968712216) (lf 29139004465171) (lf 29139004465171)) (lf 4094074909) (lf 12839492372788972978204) (lf 3244301)) (node (lf 6241361947) (lf 8412634141899923931268) (lf 1603340847750594596) (lf 3350935)) (node (lf 55528894341157) (lf 5436448837) (lf 130307900350669) (lf 3441003))) (node (node (node (lf 1286289) (lf 12080701492) (lf 1286289) (lf 1286289)) (lf 417811) (lf 5973401673) (lf 17181941980)) (node (node (lf 5838675991) (lf 102266661453876) (lf 5838675991) (lf 5838675991)) (lf 4228341807) (lf 6376054815) (lf 3408153)) (node (lf 2214846487) (lf 963880284776317062) (lf 196819964149798) (lf 3375433)) (node (lf 1333091880732508196) (lf 8707854109071898132676) (lf 1040495) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (lf 837765199746654370) (lf 8781650092566125297862) (lf 202317522370640)) (node (node (lf 1433759) (lf 10201735192) (lf 1433759) (lf 1433759)) (lf 1396149972701069334) (lf 1117012018962432152) (lf 1148553160883421374)) (node (node (lf 101715094446217) (lf 128656283091016) (lf 101715094446217) (lf 101715094446217)) (lf 175925887369248) (lf 6376071249) (lf 3424553)) (node (lf 1318945) (lf 128106595131529) (lf 130307900137643) (lf 3359067))) (node (node (node (lf 565253) (lf 12080021509) (lf 565253) (lf 565253)) (lf 3288719403) (lf 12470404365078690807826) (lf 25233924184)) (node (node (lf 3422724115) (lf 15704662122) (lf 3422724115) (lf 3422724115)) (lf 12550750362) (lf 122060556427418) (lf 3449251)) (node (node (lf 120407060603027) (lf 136354743648356) (lf 120407060603027) (lf 120407060603027)) (lf 1017924579749298371) (lf 811043) (lf 3359031)) (node (lf 6644097059) (lf 129206375243971) (lf 59930565189677) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 16912449541) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 401455) (lf 12617996333166656897046) (lf 1121531562716496056)) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (lf 68723570810925) (lf 139103053766861) (lf 3162383)) (node (lf 4093878293) (lf 47834058006599) (lf 128108474425541) (lf 3473729)) (node (lf 1368103) (lf 7315497029) (lf 139104127590605) (lf 3375473))) (node (node (node (lf 1417349) (lf 13422878792) (lf 1417349) (lf 1417349)) (lf 33538661720085) (lf 48934106505241) (lf 210015244632158)) (node (node (lf 84023517438318590189256710) (lf 125356405981236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8523341855) (lf 69825364451415) (lf 3522841)) (node (lf 4228112411) (lf 44535120453701) (lf 136904835899593) (lf 3490121)) (node (lf 1333091880732491784) (lf 6376005711) (lf 8523735087) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 3288703019) (lf 663631) (lf 811091)) (node (node (lf 1187857) (lf 12080783412) (lf 1187857) (lf 1187857)) (lf 16644513944) (lf 51133398278219) (lf 17249042680)) (node (node (lf 7969822186296669536392) (lf 119861129461846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5570601027) (lf 1585318752055656528) (lf 3162411)) (node (lf 2214830105) (lf 8560226109437932765320) (lf 1071986469458690250) (lf 3277149))) (node (node (node (lf 1105927) (lf 13422362629) (lf 1105927) (lf 1105927)) (lf 3154468903) (lf 14832672917) (lf 141303956299993)) (node (node (lf 5570224147) (lf 16912621692) (lf 5570224147) (lf 5570224147)) (lf 4094124061) (lf 1810525) (lf 3383707)) (node (node (lf 120409073901723) (lf 138554169589866) (lf 120409073901723) (lf 120409073901723)) (lf 55530505183301) (lf 15369789603) (lf 3506487)) (node (lf 15235113123) (lf 129207314800843) (lf 7315693645) (lf 3359079))) (node (node (node (lf 900799099506311300) (lf 1187847) (lf 900799099506311300) (lf 900799099506311300)) (lf 401449) (lf 122609976533143) (lf 208915598770268)) (node (node (lf 10537345173) (lf 13422362664) (lf 10537345173) (lf 10537345173)) (lf 516155) (lf 1135028616763637916) (lf 3391763)) (node (lf 10537361557) (lf 5839052867) (lf 129757943210210) (lf 3178821)) (node (lf 3154452519) (lf 14832738507) (lf 1067481769849749676) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 14630838362) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387141674136010772) (lf 8120901657) (lf 141304358953183)) (node (node (lf 711652314142883974) (lf 139650057355316) (lf 711652314142883974) (lf 711652314142883974)) (lf 139650796044462) (lf 140202699612375) (lf 3277083)) (node (lf 6375858207) (lf 48933703852101) (lf 136355080077512) (lf 3244363)) (node (lf 10994520702001000833058) (lf 6375989319) (lf 8523735119) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 139269) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 663625) (lf 2023651)) (node (node (lf 663569) (lf 13422960712) (lf 663569) (lf 663569)) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 3219847)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 6644359235) (lf 1585317652275527712) (lf 3309867)) (node (lf 88521290514576) (lf 1663051) (lf 1071985919098699946) (lf 3408225))) (node (node (node (lf 581639) (lf 14630469637) (lf 581639) (lf 581639)) (lf 7449468967) (lf 14765555860) (lf 136905775325369)) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (lf 68723570860085) (lf 68725718605901) (lf 3260681)) (node (node (lf 981886983818403986) (lf 139654889193596) (lf 981886983818403986) (lf 981886983818403986)) (lf 15369543875) (lf 1876069) (lf 3440955)) (node (lf 55528894275619) (lf 1053962173398221003) (lf 68726792429645) (lf 3506535))) (node (node (node (lf 368645) (lf 10201653272) (lf 368645) (lf 368645)) (lf 3557187619) (lf 1108007568621101206) (lf 1711436585126035516)) (node (node (lf 1237015) (lf 15704342568) (lf 1237015) (lf 1237015)) (lf 516143) (lf 8523604059) (lf 3277077)) (node (lf 14832345237) (lf 118210990497987) (lf 7449894951) (lf 3162439)) (node (lf 385063) (lf 15906513101) (lf 909419) (lf 3391859))) (node (node (node (lf 385055) (lf 15704580202) (lf 385055) (lf 385055)) (lf 12349513876) (lf 14564384921) (lf 140204310388959)) (node (node (lf 18143619768341) (lf 125356808634426) (lf 18143619768341) (lf 18143619768341)) (lf 1144019321196232862) (lf 140202699579599) (lf 3457315)) (node (lf 12819112095) (lf 12101460469257547055112) (lf 61030076801067) (lf 3227987)) (node (lf 129204361732267) (lf 14027448519) (lf 139654017663182) (lf 3391869))))) (node (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (lf 129204361715875) (lf 14966972615) (lf 7449976881)) (node (node (lf 1302663) (lf 17046683655) (lf 1302663) (lf 1302663)) (lf 170428463464470) (lf 14564270233) (lf 1153061708850118846)) (node (node (lf 10330573015638421438472) (lf 117661166649416) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 175926021685296) (lf 6376104025) (lf 3309861)) (node (lf 12819095703) (lf 128106595147913) (lf 131407546245291) (lf 3473751))) (node (node (node (lf 73733) (lf 10201636888) (lf 73733) (lf 73733)) (lf 15906218155) (lf 5839151123) (lf 2039929)) (node (node (lf 1204243) (lf 15301640209) (lf 1204243) (lf 1204243)) (lf 12752216234) (lf 121510733373595) (lf 3326211)) (node (node (lf 102815008792731) (lf 138553095848026) (lf 102815008792731) (lf 102815008792731)) (lf 13624729795) (lf 6778806307) (lf 3473717)) (node (lf 6644080675) (lf 12175328513094859710530) (lf 7315742765) (lf 3539297))) (node (node (node (lf 1122313) (lf 15704563818) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 47834326425623) (lf 1153058410315186392)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 8389107765) (lf 14832853197) (lf 3260685)) (node (lf 2214830101) (lf 1630279) (lf 1603336999258325028) (lf 3375425)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 130307900350637) (lf 3457387))) (node (node (node (lf 1417361) (lf 12482723847) (lf 1417361) (lf 1417361)) (lf 3959840803) (lf 8120901719) (lf 16980476124)) (node (node (lf 2080563219) (lf 109963242962996) (lf 2080563219) (lf 2080563219)) (lf 8523341883) (lf 8523604047) (lf 3424537)) (node (lf 4228128799) (lf 963883583378350214) (lf 196819158614054) (lf 3408201)) (node (lf 10920688686960707141640) (lf 1695823) (lf 909391) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 1712209) (lf 202317522370608)) (node (node (lf 1695903) (lf 327697) (lf 1695903) (lf 1695903)) (lf 136901614280857) (lf 1794139) (lf 141304359002361)) (node (node (lf 119309428007061) (lf 136352864600136) (lf 119309428007061) (lf 119309428007061)) (lf 1597507) (lf 6376005665) (lf 3457321)) (node (lf 2214846489) (lf 128107668971721) (lf 131407411962059) (lf 3391835))) (node (node (node (lf 1122437) (lf 12080685108) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 14832836805) (lf 25233924184)) (node (node (lf 5570207763) (lf 16643981329) (lf 5570207763) (lf 5570207763)) (lf 104466155389082) (lf 999920078253801626) (lf 3482023)) (node (node (lf 120409073885339) (lf 138553766936676) (lf 120409073885339) (lf 120409073885339)) (lf 1613893) (lf 7181459523) (lf 3408183)) (node (lf 3422904355) (lf 129207314784459) (lf 68726792478797) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 16912523388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703017) (lf 12617969311018801217558) (lf 1153058409375531192)) (node (node (lf 10268876947) (lf 139648178307096) (lf 10268876947) (lf 10268876947)) (lf 68723570810909) (lf 139103053766813) (lf 3211535)) (node (lf 6241361941) (lf 5302198343) (lf 130307497681093) (lf 3506497)) (node (lf 2751782947) (lf 7315628109) (lf 139104127590573) (lf 3408241))) (node (node (node (lf 1417373) (lf 14362001415) (lf 1417373) (lf 1417373)) (lf 1387141674136125476) (lf 66526426882073) (lf 210015244632126)) (node (node (lf 118207768879251) (lf 128654940913716) (lf 118207768879251) (lf 118207768879251)) (lf 140200551866543) (lf 52232909938719) (lf 3162395)) (node (lf 6375596059) (lf 48933166964805) (lf 136355080077512) (lf 3539273)) (node (lf 1400875) (lf 7449747535) (lf 8523735147) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 57349) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 5436448841) (lf 811059)) (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 1531963) (lf 51133398278171) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 125358687682646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 6644342851) (lf 1585318752055656480) (lf 3195179)) (node (lf 2214830105) (lf 8560262138234951729288) (lf 1071986469458690218) (lf 3342685))) (node (node (node (lf 73735) (lf 13422862408) (lf 73735) (lf 73735)) (lf 4228243499) (lf 14765719748) (lf 141303956299961)) (node (node (lf 82814444134824463330082835) (lf 17046683665) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8389107771) (lf 6241869901) (lf 3178761)) (node (node (lf 120409073868947) (lf 139653681234026) (lf 120409073868947) (lf 120409073868947)) (lf 11953832472922519257092) (lf 15772442819) (lf 3522871)) (node (lf 124256223805603) (lf 129207314768067) (lf 7315693613) (lf 3408231))) (node (node (node (lf 237585) (lf 1105937) (lf 237585) (lf 237585)) (lf 11879694480) (lf 135804653068439) (lf 208915598770236)) (node (node (lf 12147957909) (lf 14362001448) (lf 12147957909) (lf 12147957909)) (lf 4228341807) (lf 1826911) (lf 3178773)) (node (lf 14832345243) (lf 5839118407) (lf 127558718603460) (lf 3195205)) (node (lf 335911) (lf 15906480331) (lf 1135037413930401964) (lf 3506545))) (node (node (node (lf 253969) (lf 15301640199) (lf 253969) (lf 253969)) (lf 12349513876) (lf 66526426767385) (lf 141304358953151)) (node (node (lf 963857191877664902) (lf 109963645616186) (lf 963857191877664902) (lf 963857191877664902)) (lf 139650796044446) (lf 122610245099679) (lf 3440927)) (node (lf 86441664369572614550798358) (lf 12101460473106039095364) (lf 16644907208) (lf 3342667)) (node (lf 10994736874783114616866) (lf 7449862223) (lf 8523735087) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 1187845) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 114912791199888) (lf 2015458)) (node (node (lf 1187977) (lf 14362001425) (lf 1187977) (lf 1187977)) (lf 11584834534455804051482) (lf 12765570287955624935450) (lf 3227907)) (node (node (lf 50031738740763) (lf 139652339056726) (lf 50031738740763) (lf 50031738740763)) (lf 6644392003) (lf 1859683) (lf 3326251)) (node (lf 88521290481808) (lf 58829979623499) (lf 1941613) (lf 3440993))) (node (node (node (lf 1122439) (lf 14630821978) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 120960776175764) (lf 141303956185305)) (node (node (lf 84672462880915) (lf 102264782405656) (lf 84672462880915) (lf 84672462880915)) (lf 68723570860077) (lf 68725718605853) (lf 3326217)) (node (lf 1286173) (lf 13758963909) (lf 59930162520101) (lf 3522875)) (node (lf 29140078370853) (lf 5167996997) (lf 68726792429613) (lf 3539303))) (node (node (node (lf 368669) (lf 327687) (lf 368669) (lf 368669)) (lf 3557187603) (lf 1108004270018969750) (lf 141304224653533)) (node (node (lf 47830433718291) (lf 16643981352) (lf 47830433718291) (lf 47830433718291)) (lf 516127) (lf 6376087583) (lf 3326229)) (node (lf 990879889489084564) (lf 118211393167559) (lf 6644359207) (lf 3211591)) (node (lf 11678310534) (lf 14832738501) (lf 8523735147) (lf 3424627))) (node (node (node (lf 9961593105864873607174) (lf 16643981319) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482900) (lf 136903762043081) (lf 140204310388927)) (node (node (lf 18143619768329) (lf 128655343566906) (lf 18143619768329) (lf 18143619768329)) (lf 4228358193) (lf 140202699579551) (lf 3522851)) (node (lf 14966595743) (lf 12101460473106039095304) (lf 13355938164705535475786) (lf 3342675)) (node (lf 102815948431523) (lf 14966989007) (lf 139654017663150) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 16040714439) (lf 7449747505)) (node (node (lf 1433735) (lf 17046757502) (lf 1433735) (lf 1433735)) (lf 170427658059798) (lf 16711884953) (lf 1153061708849987774)) (node (node (lf 84122774184073) (lf 119860189937736) (lf 84122774184073) (lf 84122774184073)) (lf 175926021685280) (lf 6376104017) (lf 3375401)) (node (lf 14966579351) (lf 128107132035269) (lf 130307900334283) (lf 3490135))) (node (node (node (lf 172037) (lf 327685) (lf 172037) (lf 172037)) (lf 129754184655018) (lf 6107586627) (lf 25233924184)) (node (node (lf 1543675923) (lf 15302008932) (lf 1543675923) (lf 1543675923)) (lf 12752216218) (lf 122610245001371) (lf 3350935)) (node (node (lf 120407194837147) (lf 139652607492186) (lf 120407194837147) (lf 120407194837147)) (lf 15235342531) (lf 876643) (lf 3506485)) (node (lf 2886000675) (lf 129206509478091) (lf 68726792478821) (lf 3375461))) (node (node (node (lf 40134926082057) (lf 16643981317) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 52232641372183) (lf 1153058410315186360)) (node (node (lf 10182728842672787832836) (lf 128653061865496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8389107757) (lf 16980353243) (lf 3293453)) (node (lf 4093911069) (lf 47833655337027) (lf 1603340847750348836) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 139104127639757) (lf 3309933))) (node (node (node (lf 1679505) (lf 12483354682) (lf 1679505) (lf 1679505)) (lf 1482805) (lf 5973401625) (lf 140754468831452)) (node (node (lf 5838659603) (lf 117659824472116) (lf 5838659603) (lf 5838659603)) (lf 69823216705583) (lf 8523603999) (lf 3473689)) (node (lf 6375612447) (lf 963883583311200390) (lf 196819963920422) (lf 3424585)) (node (lf 1333088032240467976) (lf 5436465227) (lf 909359) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 1053944579064430763) (lf 5436465225) (lf 202317522141232)) (node (node (lf 1695919) (lf 1187880) (lf 1695919) (lf 1695919)) (lf 12416614552) (lf 52233044189267) (lf 17249059068)) (node (node (lf 6789122479188201341064) (lf 138551887888456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4765294659) (lf 6241853473) (lf 3506473)) (node (lf 2214846489) (lf 8560262142083443769540) (lf 131407411962027) (lf 3440987))) (node (node (node (lf 1220741) (lf 12482723845) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 14832836757) (lf 25233924184)) (node (node (lf 1812127763) (lf 16644186232) (lf 1812127763) (lf 1812127763)) (lf 4094124085) (lf 120960977551514) (lf 3514795)) (node (node (lf 102815008776339) (lf 139653278580836) (lf 102815008776339) (lf 102815008776339)) (lf 55530236715075) (lf 15772459235) (lf 3424567)) (node (lf 6644129827) (lf 120410416439491) (lf 68726792478765) (lf 3506533))) (node (node (node (lf 684626317392527492) (lf 17046683653) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288703017) (lf 12617996333166656798742) (lf 2072701)) (node (node (lf 10537312403) (lf 12080021544) (lf 10537312403) (lf 10537312403)) (lf 95509714816837451367415836) (lf 16980353229) (lf 3244303)) (node (lf 6241624093) (lf 5839069255) (lf 130307766132933) (lf 3522881)) (node (lf 2751782947) (lf 14027432139) (lf 1135037413930598604) (lf 3441009))) (node (node (node (lf 1679517) (lf 14362402902) (lf 1679517) (lf 1679517)) (lf 1387141674136125460) (lf 8120901705) (lf 210015244501054)) (node (node (lf 118208171548823) (lf 136351522422836) (lf 118208171548823) (lf 118208171548823)) (lf 140200551866527) (lf 69825364418639) (lf 3195163)) (node (lf 4228112407) (lf 40136939708425) (lf 16644907236) (lf 3162443)) (node (lf 58827831894059) (lf 5302214727) (lf 7449960527) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 1105925) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 5436448841) (lf 679987)) (node (node (lf 270353) (lf 12483436602) (lf 270353) (lf 270353)) (lf 34638710399027) (lf 52232909905947) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 128657222615126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 5033746499) (lf 1585318752055590944) (lf 3244331)) (node (lf 270365) (lf 8560262142083443769480) (lf 1071986469458493610) (lf 3318163))) (node (node (node (lf 188423) (lf 14362001413) (lf 188423) (lf 188423)) (lf 7449468971) (lf 14765719700) (lf 136905775456473)) (node (node (lf 10134659219) (lf 17046839422) (lf 10134659219) (lf 10134659219)) (lf 33539064504365) (lf 8389369947) (lf 3211529)) (node (node (lf 837756402579759250) (lf 138555109113976) (lf 837756402579759250) (lf 837756402579759250)) (lf 13490495683) (lf 15772442787) (lf 3359035)) (node (lf 29139809902627) (lf 981897982156300482) (lf 8389501005) (lf 3424615))) (node (node (node (lf 368657) (lf 1187975) (lf 368657) (lf 368657)) (lf 434227) (lf 1108007568621101254) (lf 208915598639164)) (node (node (lf 12147990677) (lf 14630469672) (lf 12147990677) (lf 12147990677)) (lf 4228341791) (lf 6376087639) (lf 3195157)) (node (lf 10805813397) (lf 98530627489893313900199942) (lf 129757741859012) (lf 3227973)) (node (lf 3154436131) (lf 14027432133) (lf 1135037413527748780) (lf 3539313))) (node (node (node (lf 385041) (lf 15301927012) (lf 385041) (lf 385041)) (lf 1507509) (lf 14564384969) (lf 141304358887647)) (node (node (lf 963857191810515078) (lf 117660227125306) (lf 963857191810515078) (lf 963857191810515078)) (lf 1144019321196232862) (lf 140202699612367) (lf 3522847)) (node (lf 10805829787) (lf 99135164195684672269221896) (lf 1925227) (lf 3490127)) (node (lf 10994736881380318609451) (lf 100949364644900102929465414) (lf 140203773485263) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 1089553) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 114912656949392) (lf 17114800375)) (node (node (lf 1319057) (lf 14362484822) (lf 1319057) (lf 1319057)) (lf 11584825526706189451290) (lf 12765570287405265141786) (lf 3252619)) (node (node (lf 50031738707987) (lf 125358956118106) (lf 50031738707987) (lf 50031738707987)) (lf 13356277955) (lf 827491) (lf 3375413)) (node (lf 1335331) (lf 58829979639883) (lf 7315742821) (lf 3473761))) (node (node (node (lf 1237127) (lf 15301640197) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 1761367) (lf 141303956185273)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 8389369933) (lf 3178765)) (node (lf 2214830107) (lf 15369576645) (lf 59930162274341) (lf 3277117)) (node (lf 55528357437477) (lf 6241755211) (lf 110016824868412175078228012) (lf 3359083))) (node (node (node (lf 630829) (lf 1105960) (lf 630829) (lf 630829)) (lf 483379) (lf 1108007568553853078) (lf 140754468831452)) (node (node (lf 2080579607) (lf 16912449576) (lf 2080579607) (lf 2080579607)) (lf 1040447) (lf 6376054863) (lf 3277079)) (node (lf 1302559) (lf 118211393151171) (lf 7449665575) (lf 3227975)) (node (lf 26940786663461) (lf 15906480325) (lf 7449960527) (lf 3473779))) (node (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (lf 4228276263) (lf 119311441666201) (lf 140204310257855)) (node (node (lf 48930482233367) (lf 136351925076026) (lf 48930482233367) (lf 48930482233367)) (lf 4228358177) (lf 1004422578034032798) (lf 3178789)) (node (lf 10671579287) (lf 12101460473106039078920) (lf 13355938164705535475754) (lf 3359063)) (node (lf 129204227498147) (lf 13893198023) (lf 131407344681134) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118456d862d0fe21abc37480bf01c62b7a571c3330a812b86211897295bf11840cc810095bb0b4c1424adb913e11ec56989e905252616259898495b316743324ad78b4e195256ac1d50ac92b4e44781c115a309dc44949e98f5227a456846e18e5620243704ad1959a22aa567c479113d27a64f48483113527a644784871116011c23c889f0a7e118420d819901c6094c081861113d21b92566c5211597167c2a04ac98326031408046998fee1a62563c19906152b160cb86c18d8201f2561c21f04320c2a560c4c709fd2afe516837492c70d3c20d860b0f9620244b14abd84ae0a1255dc19105ba0c2255cc0c504dd2ade1578306956b10bc13e4ab384b20abc1364ab18d7e0182557c4d509b62aba4a7c94f0fd52abe25488a2955b1aa43fd895692e71a5c4b94aab869e1122554c2c50cad1dbe3fa876e954f1acc403895a954b11e448e44cb899a132a390ca8d0e41206e23d845c8e531ca440d8628954710cc1cc4aa1947e189a3b4c7d30ed127fe014802704ae27fc3154a9f8b3a154254ec0d504f92a6e1728a5c939b00ac01289cc95330b7c3364a97851a192254ac4870c892a4e14686469523194c519c9f30ff100064238001105600a4013882704ae09c439086a90e1228ca547c6b3100e2972546c7fd0e112a2e2708a84951327e41394a87858a2792542c2df0cdd2a0e1a784e114ba27464e8844895031fb43c14a7f90121dfa53ec4870c9529ee4e187a6800300044df882294f3149c53bc34f0ac129d6297861c94e7034409a80bc94e3131c3324a6f856a0a72536c43304f9206e35887f28da300ac012881a8d4f01f435386d094d70c24303851894770aec14e4a3788361462516c7b310121d8a515c42109ae126a4d2c13509611c36534883e8003000401380250e1a1ab437388148e1b1c3451d8a2c92ef0c7c1b0481b88360dfa40ac1990209000607180008ebf04d41564001800228da388c8070d661a7e3f386288ad31ac438841e58fda1c2a07fc9f30f4d000641b862101b6207440b800101fe0b4414082df109e1a1c34284fd12ee11c442188330a4e27241a281e481ff03fc515400181be20dc31080ff01b6206c000881514560a0416f82db109e15a403e86cf08e21a7c3af83570c3a14740f2c8270052009412981e5134a1592515c827005200940ea8a2a94d300ac01489e094cf0cfc2a84a65929a1c8a531c5e314c3147c2b04a5f8a3e159252ec4e10cdd296e5258708942300a40138a1094b319ac52bc9f30f312956122809094a7146c528c6ab0f3928b601480251459293e3fe8720949b27cc3364a4b8ffa1ea2524c7f114731e8c374456988e6211c3118a39109611c42098833139226f41a284d509e620ec2f2861d096e147428b856913861e62515c1e704a61c345158308948f0cfc2aa4a45867a10d2521c72b10121d12520c629147f1aac3f546ed8fea1bb251ec7eb0fda1d2251dc1d5104d28e63468a3788e6211a51ac66f07ea19b2377c62113791b3603e81230d9a1fdc3774a3380520094518c25303d517a62f4866a945f1acc403866e945b079c4134a2b8d5a1d2a514c7ef1322158a513c2b50cad2896356870c94470ecc2584a218cc2287e26784d1143b17340394a1b8fd228663fe87fa942f27cc38f4a1588f2192a509c4790c91284612c8270941f11f43224a0d92ce1c7a505c7a90ac6282635487b4940f136c3374a0589aa116a501c4f508bd2806358872893ff1fa44fec7fd0e4209c24fdc54513f31eb439249f78bc618bc33689f58fce27ce404880693e3270c3f349ef8a8a27b64cd862c93d71fac4f4c7ed0f9d279e279845e93cb12dc32b49e3869a15824f0c51f0a89277e3b487d30fdd277614d87378d661cda4edc3451391276619f839893af1abc3b549d58b8219824e9c4830c8927463c187ed1019273e36787e50ebd27361a7837a9397108427483550891272623b845c9333266439047198f921c624e3c259057609b24e2c25703aa09c42b2871f138720243d949c18a3e150a4dfc0d5051a09e24dec47908b503ee12b8807101a1acc355871f0e8a1cbc137830701f60a124ddc22b03e526e63b787f50ea526be20389ae936f08242cd49b58a42167c2bf49b38a42169c2be49b18ff21efe40487be935f091c04849ad87aa089403949a18a6226824d5c2ed054d26a612182a4934f078c4d2c7b31347202438349a18a6600824cfc1f905512676299861c93371ea44ccc7fd0fd1265e07480e7131d2656141856313271cc44c8c7d30f71263e0ec81db12a7254c006498d8c460bbc27e868a93170a9c0c484aa8f5b1ab43d6498981c60a124c3c1d505052616196843a9307133c0394981854e25fe33f861c92fb1aa4390826e8997132c039497b848a06d24bcc68d0cc525de2fc85f701211b06366869b80c21a6c36049758bb6158a4b9c695001925c629a83b50b3125be29a8537004125b600680610d2a1fd435f496b850625a63f3896790121caa4b2c2250549258e3d9856092c317242e3807292bf0ecc4aec4f70951256e172866c92b316c44abc2c50ca925561ac83af0655254e03e86990fee1b324a8c6cd00f9253e329894d8d561ffa4a5c3230642164a4a4c0d104f9251e06a8438928b035413d494388c210d419f894188ca11bc482493f88ca245249ec02f0172054c09b807f00e5) (ReplayFast.packedGroup 6 0x8341db85930b3a19745a288b288a70dc4040807f00ca018c34582a5054e2a3409c801b08a61872546c1350c3a020c0408857104225bc2ff467b8c46116a229c58f04190dc633d88af158222cc2298371113e1354259808300fe2c4433c84ff09462a34230846708c6222c44d8b4f11260b1412b8b590ffe1aac391826d04de02fc21c833f15de229a546c8b3151a2cdc5ba879a969f027c04e828d090e2d5a59bc09f013a144c28a841b0332226c4458483051a2d5a546c8b30146027c04e8893058a095c5468b590ff21fec3ff86b30d521aac3bf879b0e46144c28a826f0836066405f889b1116120c1cb8111068a036c2274b1186e2227c229867b115e187c56088b309aa12cc041807f170a2c4432284871706222c27f861701c6066425185150f321e6c35986a90e561fec1428a2705a22cda588cb85096613541b8889f158222cc33d88af08a6187c040885700ca20845468893170e0ad444b8b891622228c251861d055606cc5a7820c962310845888b8b8ca616c44534b89970a114c33d88af0c3e135425987fb0d521e6c28985150836066444d888b09062a5a5c3c61f111e094c32b87fb0d521d1c3e6830505a21a142ec860d0b6216844538a7511552a36162888f04a62a3444d81d5069e2e1c224877f0d661fe432b4b878c26195c5b28564970b12cc1b8889f158222cc33d88af08a6187c2308645170a222c54b8893111e0b141298a8d08c6226a546c56b114e07542d881c10cb6078c54687fa970b0dc4233889e96232e0c3228a970ad6222c44d888f1602011c3c4856916212e0e243888b170306645808b7f96e214525bec59d0aa52d465a8811096f70aec32b467b948219ea4c0c7e90c5119ee56088b308a612cc041807f00ce018c51388970ca616742d885a1114e22ac2978b7b0cf6164c1db801d0272260233dc67b0c392dee250861d0cf6164a5bcc52f16ef0cfc2ab4b758d521fec5ac4b738d521fec3294b7194fe1e625b7c7b30d661fe43294ac186e2020c03f8ac0942718845094b6d89aa1a7a5b5cb4711352da63148afb8b62253a34fcafb0d3d2d9e28f8ad496cb270c3fc4b5b8cae07044028a0104d90dc61b8845388a61354259808300fe14042518b5a96c7182c5b0c80716bf20243e54b5b96b622ca5aec6010b252d6e45b808100fe0be454288070d661fe45acc657056a2cda5abc0d5022d2d56519865696a728cc3354b45929e18a2520ca410ffd1c2e50c879a88a7020c03f84c70a010dc6031806709e6134c26a84b306e222bc5a3889b0e162d1423b80a3013e027408a811708a62d462198390969b176c2938560968f11bc528c6ad14a2189a385c4b300c6019c27984d306e222bc26a86290fd61aac3ce86ad113611dc25984d500c6019c27984d306e222bc3858b459686222a385c4b309aa018c03384f309a60dc445786290fd61aac3ce86ad11361fa435487a90c46028c04e885710421c2c4e4839101da0cb419f83370042229c56688ab134714dc30e470b813e0274229829302211ab620d846f0a250dc6447868d0c4611e432284d51346229c5a288930ad6226c20d868d04a62d343e587cf0fa21acc35586ad0e561ecc385879f0a26075412b8b1105060dc41688b470acd268e346851f16a2224c0e089a29693095c13649a384a6075412b81e313462d225a8c53b0d1a215c0338065104219842e9861d169f25244b74b3f817e2cfa5a6c68d0c222d2e2ce866096931cac3d982830ac60b445a3c5d90d092d16447856b11362a5c445819908e2011c28a8b1103ca1e725a1c47316250a4e14880d505252d060cc888a967f0cb421c4b3d9632187259dc1c113812ce62408a96966f0a9c44b4b3583be1832599c59d0a81273e1ab89cf00f92cc623e864a965f15ac453888f165b147c595c1d50ac52ca620d85129413075430c856314121f6a593c2df150a2c961418b23901a1cbe3f6872e9643203458fc7ed0f6d2c762e0859296371e1c3d187329633006c00e8538962f1e043fe87da962b07544474b13833218ac28a8a5194a21faa588c1d5161f094c0f44b0d94fe1f9a584c4831612226a585c2530c1928365068284960f17743354af7898e198a57ac4c711651afe2ec86828d2f1abc455869711161afc459852108c2121c21788af0c561fa435487a915b2150a35fc52108c2169c2438b05115d1a5e05f86af08c22bdc57a8b07115e22ac29086af116611842a187a90f561aa435586e30f361f343ff8ad70ca6053c25f84831136214c40e809308362ba430582310436177c03086bf0d2e1b2c0cc807d020205c428c4b099156106c2ed860a960f22ac2908b0593da150a581c99b0a852c06071844a95ff066451b4afd8c561f9c57dc6b3100e2a1257ac53b00ce01942e98af495f314842a14af7915616742d388b315eb10bc3324af3877212c24f3c2d9140d1d3e31189e68d631ac43a74adf8bda1582569c4e10cd51abe5698ae7115e1abc3548aef11260a3444586e315e6227c0718af115bd2bce35786a915ce22bc5778893051a222c44786e308c211f444d8199008e0414578c0bf04f92bbe0e0888e95db097c142494d929a1eaa575c41b0c152ba620d861095cf118435786a915cb1fa43174adb8bda158a4f4c28303be0c12357c88f0382224c35786e9953a222a357c88f0382224c13e89e9115e)) (q (ReplayFast.packedGroup 6 0x18743f5852f06860e045ebc28f0c951646359872b115e0dc444f862108b6020403f88570106019c5a7888b01e602ec2c888b70c3a1fac258858d0d162eac22982f08b23188422d80bb0106019c5eb82d105ca164444b4bd78c42116c05d80db116619a4040807f0106019c17c81990b22225c15a825f060e290c14245918d560ab430e859109612f5612b8bc915512f4e4b7832715e52f461be8bcf8ffe2f363f687668e571cac44f4bc98ffe1cbc142427981a209e239ac7510e692e0e4538a538a5e15423f5c01d01762bca395c72b08ee226c20d847b11161184259862714a61faa5bac5db0ac12d464ef83748e572dd406d878306e22d4422b8bc9116e18a43f38b8310121764395868b17560b44142825f08a6225a5c1c34517052f261a285e30c522e0e3f787d30f722c542b34b518f0622cc040808316a12dd63c188b306e20204041845b16a3186c3118601116e178c31486b309661fa43f587fd0fda1fec4068b090ca619b44ad88ab0b3a0b4444b859314a312941534783898e1aca3bfc5db11551ace5c188a30146027c04e84b30f0622bc359889f0842135c2328b470c4e2dd444d87e7111620243bf844908960d1406d8b508d670dc45c188a314a2229c3c188af179222dc5d983450c46147c31487ef0fa61ee42b085d90d652f2626d869e976b1c443354b4b93221e12551c0a3013a215c041839707320cdc1b34783976a29445c183710f062a8c45b861f0d0617645a5861f0c8a2d062b8888f16821fb43e78b0a96831edc5974aa3976a1e0c45184db0cc2167416f85e30cde298e40787d30fa2201e5cb860c8f072ed452888a717060dc434688b70f06298c44f4783976a228c34688b709b62e0c051809f013a12cc2108bc91516203440387ed10121e0c3a282df1652226c5a0834508a2112406d846711160454088863f15452d06051809f013a0e441cb8433111e094c184863f022e2d02594c46316512f263d087a310222a2a5e3cb210cd5298e31082df08ae0d1445184db0cde20343f687b714c52ed6031806709a52946031806714a2134a5d8c6290fd22e1e3fe87fb15512cde2b589d8963b136c57e4a5194a2226c58e8b95115e2e0c4518371014602744108857067e0e441a28b87113e108426b8465166e11225c3c33f0c460d6c22d8439016e26740104a51972a22bc5d88b8311460dc42598b1d08de294431186b38d661a2a58ecb950d222e544578bb11706228c1b884b316392766051809d13b12c765c388b70bc62c725c3c0a3013a2eac44f842109ae119431787e7170e202444d877f067e0e441a28448963b028c04e84db0cd6203440588070fda1ff440487b70f1a1e64356889b067e0e441a285610a3a184c293849911560e6c58e4b959762228c1b88bb511562f245ca856b1136223c29385db08362f3434188b709b62f1c3354bcd8d1a22dc26d866b04a62f2e407860f17871f4c3e84b9597922ec45da88ab1706228c1b884b30c8a1a3432e88b709b62e5419f8857010625dc22b8b071786227a5cac0a3013a208442b80830aa20e642988533113610e41b0802108ae033444f888b08c62e525e4cbb1176a22ac451861f0c4222dc44f85dd0a4e13ac5838bc7901a1fb43db8b150ac52f16196833f1782226a5e1c80d065a0cfc3f6889b0ece2f062318bbf869e2ef620d8374976b020c03385c10a5e164c1db83210aad2ec60408083176222bc5da86010d1a19825dac08101062ef25d8cbb50102020c5d88bbd8b8217fa5ddc46f08362ee63058bb795421f3a5dac081010614bc2ff4bb1810602043008b8311460dc442b84b317622ddc44d855712ee2ecc528ca51113d2ece31184569763119444f8baf8c4618725d6c46f15412eae31186829753167c57c4ba78bc60d3c4e8866a974b038c58082df16360a12573c8ab0b3e2b9c57c4ba38502159a5d0c285132e0a0a367c6cf00f9253e4a78626973f16742d888a7173b14bc2ab4b9b96122e6650d8626972f094c4474b8388c2228c2598b8308f61214243889f113622bc528c4d714a12e1e3f587ed0f3a1ab25c1c4b3170e22bc23c889f0842135c5c14b9589ae108420d851317271e743f6878316012e461be8047111d2e0e23c889f08c22e0a5c7c34f171b11243c28b898fa61ee42b04b87911612cc5ab84610fd62dd43f6889f0f3a11dc44d841b170b066428d4b758fce20243bf8b598842135c5804b5788c218ba529c19914a52cde3bf88090fce18aa588c7a30f411ace16883710c521f9c359872b0efe2c4444f845b01b60a1412b889304fa01fc42b80d501a203ca588c4b30146027c04e84650842135c5a1844b08922d1c44580db068a2d4444d445380ce018c22984d296131684329445388a619d430e88b306e2215c41086930d5225bc57ac135096226862c882aa8d530dc4259808300ce1aa4355c01d026a2bca354c51d10ae208435489a1114d1aa645585db0b42028c04e86530ff21fec3ff86b30d521aac3d987cd0f561584584860b0a820d1420d832d151b0e4444d445386e2019c03184530d1a187c34584d3151a0a9a560c2a50b1e1872229c8af0966114c30d8671054a0a9c0f68ac1162222ac2ed852715ea168432989b1936215fa588c453054e22bc30d8671054a2b0425285930cba1a4a560c4b30106020403f806700ca018c09c801b003a) (ReplayFast.packedGroup 6 0x1863a18060801b1d0c006471d8e861c7235ec7430d791b763a186dc8d471e5c35146a58f921a92350c7c90d411aee3e486ba8deb1f9437a469d8fca1a72381c7e50e051b663f286d88d731f9435c47718fee1dc238ac7f70e291c063fb87008daf1fdc36b442b8fea10aa389c7f50e251bf63f686fc8f0f1ff43ed46d38ffa1b4a05ac7fd01691df63fe878c8e731ff439c46fb90121bea3a8c8090f151b263a886c882eb1d440ba473d8ea21cf2375c7510dd50fde3d183f68ef71e8c3c847798f461e1a0d8c7d3036118663f186188eef1f8430c46fd8fba186237dc7d90c311be63ef861888571de421546f78efa10aa37ac77b08550fde3bb83f683631bec0d846d38df206c2364c6fd036105d637b81748d8b1bd40ba40b58da602d2030c6c900c11b0e36180608d4b1b14030400d8d4a0032351c6a300191a86350800c8d3b1a7400649b78a6e26da5f6c46917f11eae2d887aa94f7147c53d4997806e265a4c7c039131d1a560148694939b147c5f645518a5e15424ddc5db14f11b4623786d092ef11a44e6441f88ca18aa075c03701d5031e01380c68193009c06441c9805207220e2c0290389071e01481c686af00ec1ab433580560cd2025c025009501260128048809b009402642f58c420bd220ec04312ed0d9e021836686c7010c1b1436580860d921b0c04306c1014e01e805284ab028c20f419d8146107206cc02f01b102860508254813f027c0ce404f807a013a028c03d00a126be10989ba83bb010c4d740f3807e03ca07ac03f01e9010602081dc81ef00fc07b419b813e066a1a1c03106852f4e1e88bd28d2b147c294852b001a071c34a87f50dfd312e2368b009893185413081c50a85311e29785c30aa531160cc830698870ecc2544c418766166261fcb610cd930f61b5860a98770ecc20547c58fa61f123fdc7fb0c5530e62c584ae8e471fb439147c18ffa1f0261bc61f0d0915462e1859307a215423fdc7fb0fd130d60c182a68d970804152407d8d9601f2619c225041930c62608c2f859a195a616c23d04760a0a615c2eb09ce19ba614c0c5059a09ba363c0610f2e1b1a613c5a10ca9309619683749847106c5b18ad28fa31f443e9879e9843095c07182871636113a60fc0db050d1a6634c800c8eaf1f943ab4c1d845e08b41414c1b817e09ba60cc61716011d563fb8754982f10341a28396982b12dc3294c13896614523fdc7fd0ff61952608c5d90d15303e0ec852b0ac5303610482a4966318845984c0b8c42192a602c345180930264f88626980330042b04c07865a3016206839096bf182c3d9cb5f0f65300e1d8832a9803184c2264bff8c1a19545feca190f99174603e86cb0d69173e2e780710ba11d6e3fa875a97f7147c2f185628f6f1fb43db8562937b01bc03685d285eb06140c489bc85e70bd404582f297f30d3c3138b0d089d2fde3ff879d0982195c0a3851497eb038c235844c97e71edc3f6880d0cd92fc64cc826c930713444c14bef8836176c2d0860a97db18a44f8856497d70ad447e4be984be2f9e16982828fb71f6c30c49958a4e2652551c1d51546158252ac04114a92f96017803108712f8e23c843697b307045ec8b3a97c321fc0484bdf830a117a365c7f50d952f664fc826c97a70c841dc4bc59246120c4834a7b8ac229ec2a04b178c322c5c2244b9f805e00c421d4b898d261a0a59bc5910966119457dcafb0c4d2cbe12c826c81fb1acc26380fc9547264c1414a8d8d1a2e223d4c2571311114e2d3865281fb0dc4040807f01fa17642f18bd3116e187c22947678b3a0c0e129861081fb164445984b3151a226c20d834f178a229c07e87b50f661ff440487a90ff61f2c3b18b090c162e7c455859d173903f62c88a8d11360d3c25988b301fa158428e8aa30ffa1fec3b3830317be18c6318861c95471e0459b4a8d8b2222cc07e843f0fd62a8c453851f0b622f14546832d0a821e9c40487b3165d2f1645985b10a3e12cc5b7cb6f0ac12cde3cd8853012620742b385610c2614a428f88a7166e226c2318b29089a137c4cb4a8d814602741a2834f15192e7e1968bc5114e2e4628f876b8b6215023b3c4b30b2222cc07e837117a62e44181c6530cae16c44538b37178a226c3b5876708c6106c3d187ed0faa1e7430783030a352e465848653173e22aa5c1c7cb0f73094c30740fd916616441b884b308c210b424384831116226c20d834f01fa184c3dc8bd30ac21ecc404879917091ee6230863d0f721ffc3f6876717211ee63298b090b3a16c45c188aa81fb120c44d8591069e106c243888b085a11844598371010201fc2598bd90ffa1fec07e87b90c7a18cc5ef85610bb2178c45b845388a60bc43454bdf8a3a147c3298a9f114d1ee61a78bd317be158207ec7b30f7220243e987990ec61e1407e4bdf8a3a147c4538bdd8ca62f6e2ce855697b31d943c0879b01fb0df422680fd0a352f4e2ec85e3116e2e2630f868292df082415547eb89062cda3d5c7ab0ca51e863d087a310222a123d5c94d0a851cae3f687aa8b231acc26385908dcb1fb437246a99712203a2c8c5910e562b3c45745918d661cac45788b306e2227c310845b0b22115c03f80631042215c04180670fd603b430e8bd312de1aa409b4bd397a618723f5c62108b601fc41088570106019c07980b70872188422d801d08ae))) (q (q (ReplayFast.packedGroup 6 0x22d431487ef13222f0c3f48a4f0a4e2d1c20d85db096a183c2b1824f19b933be23d843499cf28846738cc5126d339e673882d112623bc65a88ed19db17b45da4ceb896a33a620a851299cf0b64157866f101a204c51f86b10c5232ac46e42b7856e33960de826c944306bc510892511be24ec671c4db19a133861298ac6996b170466c89830cbd2e560ea8ada944311e45f28cb5172a288266fc429084e04744a94cdd8072096466781cf03be1a7459782b90d85336e20d890a99b317343304ccf804e00a41384cb588f2188432284350a9e199a547cb71165106be65a8c91151e06bc46f8cd1127532ee5d3890e835f32440d7891d124e23cc65d846108c6333c4884cbb84b2108465d82af19a624d42938b170df60d3c38f891104de335e241833f19ab02fc21c4cd38a5e17042a94cbb8ad624441a78449162e29fc2938799126a2ca42e084b30cbd06be0d788cf1976239a668c1d5150a0b645918c8e99770b6452e880d0e5e0c6e0ea8c8e835f0964648831b197611842318467035e241c667c33f0ad6191430d8554835f096421082d9055e2974406880b10261c8c37e87390d620a6c14e81af0236047c182826f0456084c06386db0e32149c0fa431b84b2324418d8cbb9976235218dc25906360b641578a5d101a202c40987230e721ac4666c26f053a3114183813f01520584659c123018e1b643784c7b85ca0a1218dc259084231ec413885d05b20abc52e880d1016204c3918a810dfa1ce4358844905360a74622831b035e32ca65fc5270bda1e1c405866a98f7108412c82d9055e2974406880b10261c8c54086fd0e721ac4597826f0892112c14e8c45005206dc053803b0636046c65c4a8f996a32445478937123632fc49d4a8f98f623cc477886311ce0b64547862a98f7324412c8c7b127224744938465084218ac3f487e70f0e29fc28e84490a4e24d42e0834f0aae332e19f891099932444663c25315d131ee6488c7b123233163888c5a98f7324463d8cbf11b933064068a3f083d31ee6488cc118b6203451f8c7b083e248a63dc80d147e107c40986b118f61ce45278259108e21f416c82af188a09bc14e829b165e0c1408d811f034606f412480c70daa1c4c4b9852d03e9330e19d832a95cb1e1c5724cc184b231ec3c38421124632fe232862b0fce27cc62d4c7b852a1fa4405862918f532d66488cb511b223ac4978cbd84b232ee62d880d10261c8c39786b105b20abc4f48b2e951f2a3c3f34cb5992232d448e88d5142e239a65accb5124e235c50b88e89973031c35086da996b108465a851f11e6316c406825f0df932de08f896c996b108412c8cad11c232d43c3880b18b532d642e882704b2148c29282d9055e2974406880b10261c8c39c86b1053a3114659c11b023e25cc36a8cb1818e09ba656c2d3195932be4b08660995b21141578a4f0e8e32ae12983049953293c4224ca788360df2652c09b012e1462651c4890c91328648a84d7123d327e4518019002a005c3c64c9d855e326e12987fc9933058c057813f0241325e3c3880a992b23a426b88e6942f0b644228a170cdd324e210844a908b0abc4224c919922136c27089129923247426b8926991f097c1414c8d83f6165a645c4b71245322627d84fd0031321e1fe8405072d321620c84130d81320e47e82d305393206071844e98ff060c09c4c7d896e249a63dc8ff18b624e263cc043007e117263bc18701e931d60cc851698e70c0c45c4c71880a0d9a56dc52715b531be25b892098cb3194636c9350b4e24ba635c93518d3176c2be4c67830604da632c93518ba24ba631c697114d318628f85a70a81317e3ed87a318bb14842a04c5b85ca19ba62cc41b008e0df25b3c92f16ce238262bc4090a023156045860098a710243008c518116140a627c089010a140a626c5350c392fe65fc8c4988de11cc45f4bf9919211c44864877866e0e42433c87710cd014e04e8052910f16842d88928910712dc48f487f81c6230a43dc43902b610d2426c371098a213243bc46508e62302439c465004121be25b878c90af0c8419c885690d72dec32985b111d5219e48c84671191218e473846511dd215615d85b110aa299432a485f8f0e159442dc445050d215e2c988090bad21560e089c6909b1284264880900e521261da83ad09420d0c21a484584b20704136484185a60c12418c52f067620a61da832a9043120c40bc56b0c9520262c982250b351ff612f82d303aa0a0c3fbca4306091fd60df89c08fdb145c3f2c7d10c211f8e12b8c48804320e401047e1909a1f8a3efc8490fc11f7642887de8fb721143ee47d9906a1f6a3e9c82d0fb11f2641287d28f4721043e4479790521e8a3c8c8310f2d1e3641e87908f1720843c64743903e1e2a01ec02d007900ce40c80328123008c3a14053805a014a027c02d009d01460168050809702540254049812a0122026c0950099012e01a804a809300d4024404d806a013200cc0190121005e00b8090802b0054048402190de00823f1c88300411f8643f80208fbf221c01047dd90f600823edc86b00411f6643180208fa7216c01047c990ee00823d1c85f00411e5e43380208f2321cc010478d90ae00823c5c8550041021e0438020810b021401040438086008201ec03d004100ce01980208e87205c01040898112008201fc03f0041) (ReplayFast.packedGroup 6 0xa7462280a9018e1b54376828502d2048a03dc2bb04b209bc05f857b116a22144278b7b0caa12cc25f8be3086e10ec48e8461090e120c19688cd122203040238d2708460d1c1bb82b70d8e1c6c59781b704b20a7414d8d2300f605b42bc8b1682c30aec67c892f02c2280440287f316f618ac259871882c30aec67c892f04b209bc05f816116f61ffc51f897d0c55058615d825904de02fc15b8cf9125e15ec45a884f096612fc67b843708761b0c39d8461067e1b6414e862b1222348c05487f102d205840638a39008e040a506c40f06960df24eec17309be25421bbc73b179a2a041bb8507089125f6230846f199610e238cc46108de34a448846cd8e5209ba002c48d035e0b6400286cc8deb005c3cb46cd904e223412c82bb0af61b34337880d10161c8c50c8739165e09bc5bd829d053608540d180a9097e1b0c36386a50e061c6c37981c702462b5c03d81f48d9b15ec42e888d04b20aec27384e50dea1ffc3fc87230e6e27cc137829d053619b405486cc8deb138446a84e509ce13542bd885d104e223412c82bb16f6195425984bf0a0a141c37a862b11ba188423c8be3196a10d422b80bf065a0d141c0826f11a61c943b483748deb09643f487e7149e1ce44f98b2f053619b41108d12846f005c3ef4005891a096415d857b000a000c3ff87f90e461cdc4f98b2f056e09bc14e829b0cda19bc0db80a9046e139c09186f30e3217b40fa40038af6096415d8b7b0caa12cc25f89dd000619bc406880b10221c8c39c8b11199e2cbc137829d053606dc05f843708c232943638d230e3601ec2d081f480072dec259862504b20aec27086f500062274310847917c6281405f897c8deb00045068cce8007139c15d865513ba2dec25f857b04b234ec3528003006e1bcc14281230e5a1ce414e457b84b20aec6814005891a096415d8d2d0ffe1fe43918a3f0e6e27cc6678b2f056e09bc14e829b14ba19b433781b7015208dc27381230de21bcc36c8719018e07d42bd86fd0dea001469f88ad1a7311cc3164d2d891a096415d8b7b096612fc6968d390cde203440587230e5e1ce4667829d1a4605a41424d3996f634e428289ff108d34e65bd85051a7234ec315887c9a0730c43ff87f90e461cdc6814d3f89ca139c12c82bb1a761ffc3fc87230e6e27cc137829d053619b469ec0c10d9934ee27284e704b20aec5bd8655097e277434d89510bd619b4406880b0e461ce4691829c93bb09644ee4d3984b20aec3f487e71432293c39c89f316f630c414e866f097e139c6914d3790062c4428a4ce9897e33a269ac0a7084a112a699c40f0a3134c605f8be29a5f11e424388c08af315e40fa4d2d84b20aec4568cf9114a34b4230846f1a522262696c095013618ac3f487ef149e1da413780bf08760cb419f8d2b86fe2262624c461189234a619f84349a4f2cbc15b81b712d9349621280af0895348e12c82b704de1a9405486f30245306e60d8436933326643154cf582ca14524eec2b7042e277438f49d193221be2277c4ef13a217a20d7c1af19ea2bdc4784d218cc619842e684ca9a3f149429186989a3b14bc2a94d1b8e3e293c4f98a5d123618842408a058e5a202c142866f01b6281268cc70903c5343e2448d0e9a2f1bec3d385429a2b04642554d13846e1b0218ac3150f0d27a63f387f312ce1ac44f44d118a42245a687c56b0c89283e3108a0e9a1b11f41cc4d0b92c2342629b81ff0b29341e1578191060d341607188b89a0709bc0a0829c9a03011c0f44cff8a5e17142ab4cfd808e0dfa67dc5b30832182a124c25905b20abc1244cf983821ca45974cf78e4628fc137862b017e118421b4cf5835e123457b893b195a333640986b110161ce4406872304b20b641578ccc8d9b08dc366424984de0a741828c45060e02a409f824919c7031c36c86ce99bb02a46594cc588022f4a15bc259056d32b62f1895a942f1da4373483d883611c428945a989aa036c37741af995a06bc4678ce311d106c6214869c835f32b40d881af0b52285c41e8cc5123d285e50b891f09b632f250bca1704b2135426d89230dde036c16c8a0d108933464b382848b5316a412c8cad0362236446b84db05b20abc337880d1016204c391872f0e721ac414e829b188a046c08f82af04b20c14597826f043230740dd80c703ea1c6436d45a9995a06c40d785a911b2235c26d8cc511ba188423c852104b217b4335880d0e5e2c7c2b0834508ba036c63d4cc589b633122d4ccad036206bc12c85a919a2135426d891f124614840e084790c42115c1a288a30f6a2b7a65ac4790c4219122d4c259087e331426d891f1076228429081c10c521fa45258a4f0f0e150c2a2826d04e202b42d485ab06260ae42158ab0995b06c447988e1195a24ba654c253108128862ed8b0a9147292c5278545167e09c241ec62919521fa20d8ccdd144206c426d883d114624944918cb5124217b43148aa7954e1f9a679c5ed12b506c666e8a2110a224e44278885116a22dc470893b124e23cc65a84d909ba24d431487e903621fba296c52d19e3109c3c341b19322096429387870852109c67385630be21b3c34e81f1036e06c2673c1d3039e254a66eca21035e339c4288939116e238449d892711e632d412c89350a4e18a43f48a4f0f0e10a42138cdd12220cfc23b8439017e0abc1374cdd91e6)) (q (ReplayFast.packedGroup 6 0x178c4794d378c4211f422b83450bc619b44068b1f03aa159a693c4b30cc92ef616c866f101e2f0c4678253177a106c2f1860e977b0b6433788130d62233c129830903220c1415882b313d2203c5e1880d03ca178c129889110c220ac3078419190a1a6c35b804b03a207a24f4c1990611073e29581cf0ac5279e19087a587a20d0a061ca170875001600287a50185210616987188fcb1c2c28d47a58c9e1a3a285cd3716f510f6259843686f3120c69e40c38006238449d89e9055e094c21e88e104a60abc3d280c311c2094c157825904de2cbc05f87e508c2142c42087490e5e2f3426a88e1199a10e4648832d067e188422b86ef12220d1406d837903c20a1a3f2c2af04b209bc05f80c309aa238412989e7098e3244310847908ae210421c83450e920cb419f8bcd177a2442061c8e104a60abc061843d925e1e9442242b78d721b0a061c8e104a60abc3d282b708c2238412982af116a2214427825904de2cbc05f81b7199a249c21e84b310821d1c3a2874d0e721df458887e5032e046c0618c5b0a2e0a74213841305aa0b5c4a947e5855e2cbc0db825904de22d4442884f0fca0abc59781b704b209bc12987510df6126c24c811f063a349c350841907821b6c3f68d4d8332031a3f2c0bf08c222144278429084e10e4350833f0db6244423880c6887b11845f1843d123a0cfc2318910856f238412982af056e1e96527874710810ade4708253055e22d4442884f04b209bc05f89e70966131c49382b7032e351c18586b10f490ade15b8253055e35343f287990e8a144c28a8305082610640c882d50d811f9612c875109321bec24d831d023e349c20c83c10fca144a6a6c2af165e06dc12c826f04a610a42138d270d42106436d8513018e1e943588ac693cf094c21d8437090e23345638749179a279a6a5c51302ce146a1e5c4190796182a4f4c00311c224e412c82af0c521fa45278ab305a627a26a4c3471a75351e0cb814d0a29351605f843a9a8711dc21a49e7865a0cfc4f389109a8311ec21b4cdd845e07a2666c4c7086d205e2638d2884931c8c137407b8912205a001c00304920aec681825905ca01ec666866f14ba135446a86ef01b60a145ea89670a121d141834a658836234a2bdca6504dd000e12482bb1a0609646a084db09ce0b646a1857b00061ffc3fc87230e6e09bc66e829c9a87136c00188050d621c626a0c2d900f633343374d3f8be60d3435485e89a7b0cfc21c4d3b88461122127c24f0b721832696c463120d346e5bd870b0a25342e25b8b7a99ef026c6424ca794fe1d8a124cd030492237c14a8ca709aa136c27088d711aa131c23c86ef095610dc0bf80bb142e034c09b4ca784920b6442e88270cde203440588130e461ac467b8ca711ae096415782d90e720a7408f811b05362c9c597826f0466069c10a8d0a927b1d741ab4249849224f440986b105b232ae1578caa9a17031c36a871312e614b40fa493d9a06096416c82af04a619bc18284d519221d24377872f01b60a12124cd03091a0b6449e8ccd0491279e20d8cfc849322c444082590cde297451a84d509ce246c31084790dde036c4f388cb050a281468d89670e721d1412449e78cde139c51a866d116222042468259055e33dc4f387490e8e1c8c39c81af04de34f414d493d85b2123449e8ccd0cd924f6681848d052a17646968ccd098e2e7c3378a5d09aa34bc25484ab086e10d41e88321142e034c066893d026e019404680851a162f4a696c4c7091a33344f3866f023213542554d23890634a255ccab90951344e38981f49a071a440024c5b8972316a67cc9310a4224aa67bc2d919970abc6224cbd88c6106c59481490a31329e2468ccc98f7105c2d1860a98b7046c24d4ab9830612ba537c519078a145250bc153017203624f3c259055e311414e897d8e721d1a4b4c2af05391cee01d8035194e21a2379c1d50c5225a464743778b82199215cc3cd0d35085e2e08556835f096415c8ab882c301241be4005835e0014479816111d212dc10b897d1015085e4f388e882c300140d788f3091a0ddc406880b0e5e286439c897d04be0b940b082bd0caa085c14d416185ca130425f889110562ac4376825f050a05845374377800a06bc479873b06ee316c25984d509c21424283850511ce188423c86ef196a2f8c22b8649086a036c05f834502120cb41c088bb11ca040450b837486ef0ddc45d8a27100a1ac437947f58b7a1fd254dc25f18f51bce16c871886ef0b9462d895b15360ddc4738a190de51cee002873b101a28fc31488ee8e7700140d7873b11e532761e386c0962f18ac3f4897d9432289a39dc8ef14821cea438c4851a511cee4778a2718b6233c28282e50c561f9c4b3831a86ef195c32982bd057e0dda38cc2b518891bce310848104be28122bcc893002a006400b87d286ef1384473862109ca139c4488861105617ac4a8869b0b7616b44758a7511d900160028c9d11c105b6232891c800b00140d7816d11ae0b9403d416d800a06bc16c816d0ff227cc656416d80f62284438883b0af634ec65e407b896e136c5bd8a330cdd001600288e1116a213c2468259035e0aec169857b00f61c7c50089670e6e201414e829b16f6195410b84bf0d4a1bcc142816182d202bc091407b82c224e42bd8259057609bc03d87ff0ff2201439787370d62) (q (ReplayFast.packedGroup 6 0x77c64ec2c5060931fe12b82dd01d20a12614c62b147a0c1a5d2c18b02212ade1698ab6973f10fc12b80130022003c06d80f702fe0a140c282d310a30a9c3c8417982f203da2c2cb99155101ae0078011002616143f0806b0fbe11cc31687f1162206645cf8b430a3600c43c684d700422f9423b841b106916160098011001e01ac3ef84730c5a1fcc35887f116221fa45278a190332095c1628c2904da311456182db05ba2e7c0cc8473103e20640118b430cb6146c1f58c9c80d7214416e82db001e0044009806b0fc20b145f2858508c2120c41c8835174a1ffc5cf8aa89827137c6994ba581c6095c40f881900461c8c3978a811af209b4143834703421a644ee895106963202428c00f0022004c03587e1058a066412b83070e9216143978989107101ae0098011001e01ac010858588f22f92035c19904ae01ac03480130022003c21f846701c600c43c6842109ae2e9422588510f122a0430f868d0e6a1e7414282d105a61a1c3428791081231fc27f82ad011608342c28c130cbd36ee14786489b7316c432d4c21869e30826dbc57b0ca90bae175828502e219ba6dac3c90ca5340e1658d02961b18ac586844c806300c40178db3898e10ea39fc6a50e7d0fc61f88db186220e8a6d7c735050d33d62718cf49b5b03a42254dab92ce0a1a6d4c45f08ee0d826d3c6290df61f9a514c1d5145218a26d2c4d50d15341e16b8d06828f0c240a383049b4711fc22d43018fe22c443f78bc30c1e0c0428d4da1849630b43064d9f89ae2ca26cec2bb0ff5366e20d851a9b33070c160826c973f12cc5cf4d9785be0a0a6cac1950a35364e0e08b03960618a26c8c18903060aa26c7c6ff0389363612981e297972f2c5944d878df61fe26bbc401095d356e2de82c70cb52be60e18af8994f17142e18072988f0754294828701ce1a7260dc44d16961592505ca2d06f927860ea80e3069e011c5fa87850f122894375873503d2040c18082888ffb0d3c235804717ea329c1be430d86a60d544a940cb8c42247431c86351416032c47081d5065a095c57b8927084227844978cd3067e24d44888527069e1e1c3da8564819718e430d8d8d125e2df46c6892f1276095c310891d0c7218ec30d88b7116a2214428884f18361c2439687470f6a1f346ad88e103aa0b141298287050635dc3fe81e30c1a07a418580db01ce03a416882db120606dc2f2804503160a942a98c47181a254408882250d3201cc18680cb0fb9356e60d872d04ae188448e88cd01c6361a60dc93b04ae18ec1628a19149e356c60d4d8d94160cb431089e11239362e18f83669b13119c26f8c809ab712cc32d49e18a3e14ec12b88b5110a23840ea81c113c21e9c3d889c312ce15a45b38563050e079c1a78355185a03a40718d5a9417095c31c861b141624ec47082c50aaa24bc50fc5b117b1282e12b863511c2282c48186610b3a198c50f892f055e2f6250fc8b710a2287a505c6350cc2186c31d863904ce18d445b88510cc61554497887b1b1232bc50589349b1310e44c18a17044a0aaa6c3c28703aa23826c2c257058a2f626c0c2b5193527ae30589eb0c51282e2ed8521051a23cc4708ba903aa282a119c233034e07ca619c2a7055609046194d6d8a3a35b42a04d5f961630f652587cc83270b240c9830a97f70a146bd82dd00f92cd6395872314d3150c221c61504d90db61de833486d7357c2a0427f859616f432a422f8b62147c2f1836d0cda08bc2b087b5163e28643e7865505fa1832117c5e306da19b4335851f0b620dac1f9822f0f9e1f343958b1f143215045fd8653061e29a43ae8357088609fa534c3c90eaa0cd213fc27f0df91c1601d8d80845f178c1b6866b07e60dac01d866d045e05cc28f85b11aba182c35387610e0a15043d688010a0e194a382c3f3061e13841ab436d8bc6147c2d8880d1016203c3958b1f14322f0c4e0854114d22fec59a86530caa357410f81a10792053c363870512ae07121b5c5e30a3e16c41b5866b101a203c3958bc3187a15021b5c34f068a178c28f85b109aa0dac6ae889d0f9e1cac51f854106da189c4568d838c4211e422b436b8bc616c46c1860d06d629a43d387ad13e6200433682fd0ca9360e01d85e30a3e16c43e787cd0f961cac50c89f31382150453486530caa19b410f8333029e08bc6c0c69b1af90dae01d85e30a3e16c4305860d082e0dac2a087a70f5a27cc400866d0ca619541178d7d029e086c34d422f8bc616c411c822f17f61ecc3064d7f82fe03ca6bec3f302e625426bdc28504720a1a1a3c423068e11326bcc0c104ba09ba6bbc93512eb149c4ba4d75802e006401f4d7388461a626b8c45d080a10726b7c407083935b619684349a57026c04a8d2a9ad70a6c10ac1a3042a07d20d2c1a5038d293652687f89ad314a437e4d678ff21d4424c473d8e7a201208fc11f0236031a6b2c3811ac70c7c1a14ba983822ea26b0cacd01fe2c1a6afc7ad0df1357604d80990c1d0b9e17385eb0cd928762e58a1c9ab701f46acc6b50095355e29387869aab118c1a78d538ac2184c2244d51857a353c55884bf0b6e194a6a7c4c1057e195a69bc79d17ee33a455842bd857a340e2dc8654966b2fec2d88b3513812f2e3858652977b088432a4005800a23cc4678d0305b2094c5de84d509c2239c69b88e50836353c5e5866c9a9f) (ReplayFast.packedGroup 6 0x276269fc5b11c121502557caaf114e2714457832d0a3a16c42a08c7b8f5a2b3e3f78628955f0c8c041852f0a662f4c531c78b014a14bc455889f09aa2714457807f0106250c27f8e0f138a22bc28e8853012620742ed85a10c4e1fa43f38a190f82354c6a8857f06a607c44b949c581fa27144538a631a46226a531caaf116e2714453852f1156298c07e8acf12f222ca567cbef0f9e2c7c4dd8ace955f106c4e288a70a5e22ac2ed8067010614c41dc8a6308c203f428e885301262074557866b1a7e20344078811163e2f0c58889bb15b631ec305860f0a26146444f85a5045a0524240869b111606344a84c638ffe2c7c2b04b8f81a210ea4e2ca6301fa1474040807f0106019c29d847909062e3c44f889b017e318c1a785370a6a1e2c0688579111e07044e24df38a6e14d43c54b8f8906382c21d4a6381fa10d41918b8f114e10dc05f832d1c0e1474040807f0106298c29b878b01a215e470a88b71c222a14406872b0e4637ca70ac68d116616c42a087ad10022562531cb8f114e03f421a832d1c0e22ac2cf85db14c622dc34688b318c2292c3e6880694c7176c5c788a70b3e03f47088a63160d2e3e07e8435064610dc30d851d010201fc04180670a5e14cc691836111560ee43c5889b0bb602e406680b7095e222c22e8c9f113e108426b8b8e9c271aec1834e118c36020403f808300ce1354270889f08ae116c26d8aaf064e327c1dc84ab0a6e02ec3c54e0f912e383609a84ae9c131eb440086529c0f186c32280fd1c0e152c21a4e079c0e22cc30d8645114e16c470488931682176c45585370a6a25243c54e09914e381c4598e09111d382e19183429c1316c428e81c10a861eb440089569c0f03f43314e058646376a701c7870e5a2622700c421192e13aa0e6c261039a365a6ffcad90a8137f62598b289bf30cb46fc4dfb8952327a6fccaef0a8937de11e830c9beb035421b4df395de151430a82709be3045c08a80cd01ed37be1cb8d8b073137b62cf857c90b7185c42d47a592961e924bdc97b054937ae17682070bf21a2c30d85949aa7270c53f8d529bd30a340274b8f88d62e3a51ec479086906c621381b08a1316ec57145058a1214146144a35947a18aa118c66d146a20b4118895097cf2f9c4804547805600a42a34de78c52266c5664de581a2035c09c4d779aee12aa6f1c88b002e006400a87c89bc3095c1414ddf8bb623b26a2c8cf1936238a18dc31b11ed34ee12886c096270cb421d8473033218ac3f88a39017e32c235ec30f1a7506e61968d45061e11cc31787f114720664429881d0202041422380dd06de2c4c1e483350ea61d644b986bd037201326bac32d087602fc0828d4306de226a007c00f1ae928760078a1c994f003c6534caf801e32ba690c00f1a41021e0078086989f003c627484d801e2132042c00f010900fe007803e8113003c0444c79801e31e2021c00f0085260e00789828997003c26549ad801e26b2039c00f00e5258600789609bbb05541544ddb87be0d0a6ecc48501b1375e67d8ab09bab12140884dd387a20eda6e8c5b113812fc60aa81388c13095c5f8862886e7003c196840d008600f423083730c11373e06b827c9b871384289465b858a196a672c44d07e6112a0b3c0e10896059c0804cb181c6040260ec42109ae11225f2c36108bd05d608e82d702e9093612681bf03c52e7e023834906f513ae275866e941b108426b844a90a312a441cc4090b2520d62fb84f70d1520b60b281670cdd209612982c517fd207e18286550d7728643a3460987221f620bbc23902ed05ee0d481a104d905de116830480d714bc10b4069814e25b2017c6090615003e007882d005e09f2016c80d1515008e12980138836183a007c00f00d620942438be48023121c088400f801e004c00886bb0f22370c41c806b104a01a4017802d0fbe119431587e70fe6259c358802302f60b4440f81770221207e007801300221f7c6e1883908ca18ac3f38967173d05ee035882504ae01a4017802d050a036c0bd81109033036c5d246b78582339220ac2ed05490bfe160826d0063086418240239b8620e40098011001e1f7c232862b0fce259c63f8a7f00d6209412b8485106a214416d8c1d00461094073834f0899008e232862b0fe22c443f787690fd2293c40f881900461adc506895080471b5c011819705fe32c2011c6d7103e004c0088023001e3734063826f058a0b043f0869b006210543c684d70a313736161826f029a366a60ec267052221441688c1d001e004c0088dc310721f7c232862b0fce259c12b81d5050d3076007801300221aec3c8806b104a01a4017802d01b6043c0bbc19b02ee0a9a428cdc31072004c008800f0fbe119431587f30d621f9c4b3806b104a095c1338069005e00b414280db0522043c0bdc18b033605ec0bb8850965f1194161819718511aee6e1883900d6209412b881f1032004c008800f05a60abc5f28461090e12143ef88350c5630a43f487ef0fce1fcc0cb8191149e1da44b386b1165e09bc6478285060a029c0ef8c1d018e1b5436d807d0d7628360248a0c90a3004c008800f156e21426e5c47b0871372615b80489b8f1c0c0e34dc587e615826e1c06b104a11ec5f24dc1970e1d1a6dfc24705f136f610382ed055935e616282df04ae203440987230e5e1ac413682831a67))))) (q (q (q (ReplayFast.packedGroup 6 0x10da5a0c8b3010201fc0418579058a22bc44781c10c112c4e5898b410dd3052c3744b41916616c4040807f01062c562bc8d85111d2bb61698aec96271e0c331414b82961eb43f78b99116e34e40dcc8af0c3e27120a5c1b9173222dc1b8814b0d26078630f861c8297052c45781b9116611cc28f85b10a8206640f0889b15f60cb42598d431626227a0f0c6270fe22c443f78bc30b62147c5cc88b70a12106c57489eb0a32146c2ec85e509aa130458a8bab09c6227a0a5cb99116e187c28f81b9116616c42a0832d0a76028c04e888f04a607540a5889b09060e641c88b41068a17642b286850f7a0b4435889e8837306e44578b99116e1e0c4bc41b988e6189c3f88a390fde26443c1851f03322b644e08541065a06e42b2843b017e04140f0888e8373066423981b91aea227a111c257050d052e0cc841b08e2024c40e804704a614fc0f4870f144a079451c89d70e961f3c0828cfd06fa2b1c4f486110c1e052c1998223047a1c12292c5250342150a6fcc65f11652c16290859f160937ce2fa866d047230226d4c32d0a8134ee5aa866c8a7f011c0cc8253083614643ce879f03ca2f345e181eb19fa14fc5744063810201fc04184d509b6327c03184aa987f0874111830a878f0f341e3851a80c70ed40314c098a3e158a388c7110cd930062da8ab097e70b7c28f81d517e6158a5ccc88f0bc630043c182df0cca16745cc4c01916616c444782df0bc62e6661f8b0a9717147c3dbc1d50f6d1e2e310861c80c701fc031878b0036082409b478b810201943c5813504152dd626d8a8496d70c941b04893817e09bc06a889296b30b1412b826e90af0cec42b4b37869e300258bc16f08952c564298093103a2bfe1258d3a95df16e4128860c8bd717ac174866c953f0b1c2dc87fa946304d425549ed808e28c24ecc32d153d27161b8861c87eb0ad432a43eb87d60fd4305480785be26223b5c3b509511ace2f589508d5f094c185469785a20a92017c02f0a31161e193836088eb0c9c1b34371938a22bc63d8587065a11d4453837111661e0c28e8dfe8b0f0dc445984750f06229c051809d010610ec21a86970a6a161c35783931a860d9a357c371116611d43c1843b114e10d434b85370a6a1e2c066888b138a22bc04184610c4e1fc458880b71136122c5c584d515fd161e03f80810106161c64f8371116611d43c1843b114e10d434b85370a6a1e2c066888b138a22bc23086270fce29fc05b86af17162d6444f46af8b0e11d41b888b30f06271403f808309fe350c2b6458786e222cc23a87830876229c21a86970a6e14d43c580b9095e161c538447f88d230244dd447588fe12cc23a87cf0a5e22ac1b888b30bb619942ce880688ff11d435786b3113e1e744e288af0ed613543568b431136222c23f89d88ed71acc44f86af0a62186c041876b08ae27641b0476b88ea0dc4459852f0d5e1acc2c8889f1156176c3ce89c5115e14cc298878b0a3a028c04e808308c21dac313888b0fde06644c8851b0ac2106c1a2889b0cca15341c946b38a62020c21f83670a5e1abc4e288af1156028c04e84650c4e1fbc4c889bb11360cfc1c946af86e222cc3c18371116615262a4866488eb2714457852f11561474051809d163e28fc359854b0c4e11844f684750d5e0e42359ca3f163e2714457852f11561474051809d0c4e11844f68475072e1abe1a28b7486e31abc35989c5115e27b41b884b30106019c57788a70a5e14c4299878b0d562c5c44b4aef938a22bc59b86ae94c704d415549ed88ca1642357c9c5115e186c53186af13da119423a889f1a52115c4538345162a27324f6c9c5115e27b4357843514c62dac4538323065a2e6428e808100fe020c2a285410b4e22ac29b878b01a22bbc2bc4b6b886a0c8c4e288af0c36020c694836108ae189c44f87ef13222daa5ccc6af086d2abe2d385428d5f01fc040808314c6019c357852f0a620ee42548c9f155e227c21089c5115e14cc3c588ab08c218ac3f487ef1aae26445b5843b01a2095c2bc4b6b8a5e22ac19f89bb11352abe03f80810106298c03386af0a5e14c41dc84a9193e271445785330f16019410684610c3618ac3f48a1908ee0d8425b845f016e02ec155889704fa2dec2bc476b8c3611fc0768be48d5f020c040807f0ed615e43578537155e271445784610c4e1fa429a878b14c610ec05c80b70956327c5c58b6b113d2e2e29a861b1b512dae28e842115cf095c3c34aaf914e271445784610c4e1fa4525851d1bf11dae45389c5115e118435786270fd2292c29a85370f161474068843b065a1daa357c8a708c22714457851d11561abc2d38b0488eb226c4e288af00ce11d44458435086e03341918e0b0a661e2a531ca63116e27145b688ae94c72abc5314aa1858a09ba531c43508c2298c5738b6b138a226c55087cf091610ec0668bef1be622aa5b5c08100fe020c27984b7193d2a8623089c5154222ba573c9c5115e2e6458488ab0a5e2e2a531c08300ce350c57388a70a5e14c429983b914c52b9e4e288af1a86227c23084d50a3a16c431387e90fce292c50c8a7f15ce150429b85350d7a1e2c32983c906d2024c040807f103a020c2608335087603443ac857904fe0182557c4d5010201fc0418aaf09e6327c25b8b6b08ee381a5b5c9c516d622ba703c4b7065a147469f88a70a96) (ReplayFast.packedGroup 6 0x18c27b84f917c138ae1ef83e1087538a64e1896715aa389e30a82869c4b0b7c1424e238c36291a0a1c1430c51388631782d30285387e03189610b291bd603180190de938765fe860a9c37100c70cc4b10e9e12a470bc15512f1385605b80f29c230bb415282430d1530d60c48c349403075428f81c10a8a1e9c3d889670ad2280414181e305fa09b2707c25313d226fc4654e0988c62aaa703c4c5095d38160318017002a00643c84df98b2637e42cb4dfb8c3619f42c94df98a6e082e120820a9bef018c33184d1195d133603184cd195d37b64c8880f15152d2e1a7846b13762d2c22743b1803e0ec4106497982fe25e26d7c5a111d935fe0c48181095535f609682aa9a8b0d7422b4d13811a023c17c42998532126a673c5ed11d9331e209860a998707540ec81c4990b149c2be4417882e0ccc1ba47e395621b0c03e87030fc6368215ec2330e262ac20a1c7f30d621f9c4b387e90e72286415a825f144e0fd415e8c8f053a0a6c1e681430b422ac40bb81a71a25304e2908ae497ef03c4042404f80c6013a5d6c65314662a125ccc19119ed2e5e0f6857e96a72d4c2294b6b8bda2fca5a8c25f11c52d3e1e983b895f3361c3294adf91f62b1642988d094ab23ec0e088d0943f238c15a8d4493c3061417849d1896212a40aa8136938b16c447d4979817604da445c0630d0e222c34148b791762104471400f80c6005400748b38a3e15021fcc20305490f3e1fc83cf033922be077845a915727445a648a789f617dc341489f848e17fa44dc063002e006400a87e0911f16742c98886911706140ee4857922a23541628a1e90a716c46c2481d88d62782001c267000516ae2d58af88bfb018c0a980728bf717ec04785fc8f0719a4002477f8b622ffa186c03b06191c161338004800719a400146b38072339a2c8c46912f10dc6191885686db14846f6430188c6304a170c52715bd06e62f6866c82970c441b640cb8c3e032a07ec531198502761ff8b6a812715347024083817635fa040c0cd017901fe52a806380c6226c0a588a706e202042b588af111e094c314807f0fdd0206031889b0296229c1b88a4680ff2f0c5bb859d138a1dfc3064065858a2d22031c0650f0606e445b8065010201fc04188b3173222ac049846f08e2118c457888b0b222d3c16f80630af2223c6bc866e812706e445b85e3037222dc4598b991156019420d8093115e0274040807f010619ac4088b110a3206644458b4f0af235e4447409d81fa018a049c09d0b7216dc0dc88b70836214c1968093103a189c38887ef147e0b8418087690d6613043828374837306e4237841b10a60cb41b88baf113e0d3c5a8862e8f071e0c332406783222b12032c59d00ca019c457497993760d3c55f406788de2e5c447406580ca019c4e285d5175a1a3407e88ab0b3a106c4bc4bad81fa019403389c50cc617525ccc5a10139018e1b88081010622dc300859500c6164a4bcc5270bb6020403f8083116e182c3e687cb0f8227cc2be8b070736135426d8dfa90a72e644578853113e052c453888f170622dc07e837100ca019c2ab89c512f217525c1c34f0836118c27085e31aa62e0a5ccc8530296229c447889f08c60dc42ab859d172f2edc66349c58296229c2ce85c11389214e21f859110a628f44574853975a214a58ac46f0c5d271604e88b290a711bc312841b087e164458a859d138a22dc348865f116616842db85b910a622aa4e2c6231389214e21f859106e2020403f80830cd21acc26a84db193e12a4031882d8c021652359c80d172e1e744298093103a2fdc28c866b0d3620b43594b9789ca17a258ac7cf08362e5c3084b13857636da174c2b5195108e615d865484370b7c6f0409d911e214c049881d047222bc0ea86290fd21fbc3f38a19144a26444b389c5013a15942b386550ca6185429580a3097e130414382830d361b0c0b78c470436227c31188b6813b18a43f38a7f12ce27cc3f78991144a1fa450c81d510a6024c40e809d113e188c45b86531856195425f84c101461a6c10d866b0cda0ba46be421b90a6024c2fa85f312a1028e10f821b03c502761a2814b114e214c051809d0126207442d834f11360cfc1c884851116312c07184e3050e0a2430a826104c637dc2b14aad90b62c0244bc32d0aa9224e05f8a3902091fae6d787bc8473052c45387eb1136223c449888b08e2011c049881d0836066412983030f9e1f543eb81e5179a2c4435881e903d633f41be851b0a320c2c18481930472087c1e48704912703f4040807f01062d3c243857912ae0b143ff8723086e095c44946e9955a1f320a5c08100fe020c5cc88b70296222c374889716261a344598b4f16292d061628db695a32f0c18148978dd203f42ce88970b6237e244bc6e9173222dc34685b111651d9e2328a0c8dd31ba4568888f04a622bc31487ef144a07040ea81e28dd322bc37486290fce259c3c18b41112e097c1698283111e1fcc35887ef1786214c049881d1952094c0e882b105662aec3328c850ecd2d0614a88af0dd218a43f986b10fde28945e187830296214c0498b41111e1994129859d0c22183457483ed08322aec703807d03aa1ad402581e89c0f1ba412987f30d621fbc512864f0126207416d81d1060a051c126873f8e7e0b3a5a0c267052117462e880488dd31ba45a04d75890a)) (q (ReplayFast.packedGroup 6 0xe2422c8231040201b401e84a905a2310c30d858d0d063b4c3d887ad0d621fbc31487df0c7e1e5c0cd8df11dc327a43e44ed38b6235b2621ced30b291e962cb82a1095d0bde123894b010d082e3d28d7f0672152c76782f71afe0ce43d2854b00fe25fc76784ab188604dc036820b0b2a0bdc769c67d0c39310e62180148f4b35fc3d282f0942312a425589e71d863be23d2c07f0672091c33f894b0f4a0eb40438389142210da6fcc92b127208bc49b4a11847e0904770467f848e32346fc433980fe0ce4508854b05a20cec7398eff026a187433f87dd0fb63b4c3cb4eff94623bfc2544f0b802a10047064edf91fe24c449b8edf11dd3c260668436972b24cc5ca88de9ccb0964732478391fe1e0c49c49f7927627dc49b4f0791fe24c447782590b423992782c9010f0624ea18dc31b11a9284650882f29e0723fc477825905393b860678ee09e0323dc00188e69de7168447e4eef8b4224d2508c3390a9625fc777496984b225a24aeca11105d0ce6779807f1ce604d477f8665025a0a846bf832d12ba0be411f808706723b824aec4a905a20bb44ae84f30032226c3ed87a30a42169c2a087b10f5a1ac43f7880112ae15e47808be1137e378c4f486f49e0321cc3134eff97a60c840444ea59d4a24ea52aca5511c53bce77982f29dfb03440434efb8bda24ca779c07f1ce606047618eef09ee19fc7798019002a04dc03783431df30e2421b4ef39de63bde191861c9deb242449489151dc62312779cb3d010d3bc647e88fb1bce23fa777ce73030212a45e9808f05e13ba60ea89749db724bc56689349d8702e47614acb925a2b2c4994e93910e1952632cc65127501fe7498d7f002e01fc1228edb1dd1091629982449dd301fc7498d7f002e39cc096823f04823ba2776c2c511d53ba677485709dd718fc13b4ee9867a3b86113807280ff3a4c6bf8017048201fc770853303693b9e487893312363b8c4654ee5904a2342771c0e316953b8676d808b1dc20e2400d8e731d8610da770c08b003e006c1a1806f026e39ca76fc5a104713b5e4438ed712593b7632a88fb057623aa76dc5371d9d0916122820303693b6617682ef002d3b5e2cf89329dab23644948ed383722c845ca4ed18bc619b2767c24704821652766c8e112d624e2765c8e1127624bc481893504a6176c15a877e9d93023c17d4ec7800a240c762c22f11f53b0e0a981369d83239c4798ded1d693afe4a0890d08c62462749ce931d7b023c04682f09d733ae44964ebb84b228ea75ccacd1265164620d85909d6f1ecc5f74eb591ce23b44dd88e49d67149c2b14eb18bb628a2757c929122a24241a782e09d5b17b44984eab8bda24a2749c08f1aee0a84749853300813a4e6bb812d054215c419e8e9295b7075456d4e9b9d36243a754ce97110e3a94542880d0e562c7c753c541125224544dd89089d4b244449a8c65187a2fba500c92d11be23c412b8a009d3b3a74751c93b09c2246a74ece9d1d4308bc74fc4e112293a76470892f10a623ca74dc93b123624cc6f689ba9d330a84020c04103693a5e28f852712513a4e74980729d2b138448c4e93811e3a4a49fc93f125505b60b689389d2702841134e91922a2b3448b4e8f93d21ac43d84e8d8ade3a2e19f85749d13095c4b54e878e5a1fa431388c90f522462741ce8311dd3a164998de712593a0e4768de711d53a064c782829cff04b425584f51cfb0be41534e7b845e1e8a07bc17f017603da0f3c1c103cd27c660489f10c5139e62d085db0a4e15842bf87c10f6939de22e845b080a161a73ac1d30be2158a72cc0171cb122ae29388aa955b1e043968aac9ce735dc5e984ae933310ec21a80bf08c226641374e718842135c2328448976f094c5db49d997861da430589d906e939be23d8df49b93065c0cc8dc89cdb03546e54b9997320c225dbc46f176e2ba265bc11b196d39ae07680bc9cd316844124e679752167c6af4e65857608e439ec73d0539351623b8d449cc706ec4b94e61887221ec06c4e5f896610d272ec2c5060d396e45187e89cb3005400c87dc9caf1c0c3614b97972e0a9272ac2b50b42094c5ff4e538032005400b802085670acc67b4e4b8d261a1a51ac473146a27a268ac4b31a291c6615a87191c961d1a728c32d1a7d327652c8516857302842e78226846312ac254812d075a01ca034c2df0ab614a40344149858a1d243ff880d193a0c1c4ab8aa9043a08c40a482b89c9f06646144a9395262a5c244857080d30b1412b866d101a202c40987230e5e28643588283050a2aa44ab82ff04de05ec0a683cd00d12f1e55d8cf695b717b45e38ada9c9b28641fa4e4b94322792724c9bf118127a612989e882870b4c0a14e4794822792722ca410cad390e10280169c83149c6d34e3f943a199271ec2ab030204e271dc277052609f271cc52115ae169c4d84031843e00c271bc13900e6060471ac1fd054937a60668d7480c7018c6f44a1d80c62872653c063194d32be0318cae9a43018c690401780c6005a00ac0630029006603180189913018c644498380c6260a265c063099526b603189ac80a3018c02841dd80c60772039c06300e52586031896097e30aac152818117e125ae0ea896b0c5138ce03184c9098a01ca718c42109ae2aaa717c46d0c5d2abe2908aae9c5b14c429987de846f018c00c823697c3) (ReplayFast.packedGroup 6 0x23444e2851f0a82292c3e68b0b0bb2176c34288fd0c7e268c13c87909ed70e2430f820b086e268c0688d810f2d3da67468f678c3e0a42771c8f511ee22f477188fc93f7237c478851f038227ec4224be983aa2fa27b2c657056a2aa44714f6392362efc4874f61856a0b144714f5f988233ce32b86530b422faa5cac00512052c865ca8b2119e53d76202836093bf277c67e4f5b8b4218327acc8b5109e240c0a1893a9d63149c75840bb817600fa7abc2d312053d563b48cfc9d2b3a5449c467f92b619fa7a9c0d3086d21461d9885090730ecc41c4c5598aa3b0a0b5cc530951048e14f829b02d6048a11ac0a7069a0d244c7421d8c1e087430541f5853e0a7411a81f49ea3049c0394f4f802a04ac0fd80729e9b333c41542918a961872087c291021d3d2e1a78ad49e9323dc169831a9e8f23fc6c088dc9e8b2f4c79884f70d113d0e72b81c49e83094c46c4f3f816e00fa017c199005d3cf62c982430b3139ee00a889b002e39ec72c4f3b8bf2323279cc26f11d53c9e684808698ab022c3008f24942312a41d984371422315479341fb8bf207ec2ca4f378262021279acd0900e53cce2a08f1b929a08e276eced70c4e1fa45258a191d72150476e420b841639cc78d84369e63100c5e94f2f88ba02dc63c4f2d8a6e390c2ca4f2b8a6e07fc2cc4f25824e04c479280729e5312a478d84ae9e4f12ac50885fd01723c9668480849e473b0c13e4f2192362aac4874b5184ae2d4278fce73199a3c6e0c18ec29e2b0d4c224417988de23d208bc11704f205e40894c65925e24d449d8c65129a114a679c90119e624ca780c2d911f53a3e4f3834307ba12a24d2c43104f90a4e21b829304ed1e9616c89008de7070447842fb802a04da122c90105a61bca105c4a9142202345e9407f80fe0cec03f81e1866e15c203fce8d041601fc12282fb0a9638cc0f08f0085f7091403f83dd04160cb46b28343099210cc2638e3307160e1c10082fb1e0214dc3d284a505551e962cb82470c0210244d2808885f70b4417682ef1876066c17d8015001e226c37a87a31baa16c428f85411d1e378a122ce8d0f4a152c62181e105f2082c746807f07ba1e942a581e10866091478a47a580fe3a3410584b3065a10cc2638e3304fa3c6c3d24dfb8cb637ea78ece970ffe200439587c50a8231a449447a59dae0b443d28a009e370bb430f80a10c3a14e40fe82268adb0cdc2b64f1985da13dc00c445584021662122c54b041601fc1ee808f048a021c09a80bd0d56115430e4f1789c2245a621c18918853c56047808b048a140c35580869a23344448a4ecd91e6095c7664ed38a6e3b4a789c931121a246449b8b0916ca26ea788c4f31e1a07745d54f0f923623c43d488ca987713dc2fb8c3a9e1b13cc5d94f019d9e08042ca859907661802779c937126223744778ee18b423b262ed88249843234448188e311ea23dc45e81d509c2118c61042f39e022472105c20b05e519fe56988f68417082c2a581e10cfd3b1e52189e89be3287c478497f91fe2dec477467f80fe25fc105833f086610b42638ec70cfe082c2a58ecf00fe12cc16880531be20a444f081129d8f29b403f497f8416152c5d742f7803a0ed417b467f8cfe0624105854b12fe3b1c3c58ec89d8f3a2c105497f841619fc2a5897e9c9f393c77986529c9f2dec6fdcb0911d9056e0ad827c988324cc48789bb12352b2e12386828cff01fc7198c43047e0bc2105cacb00fe082c250867f03120bc2105c20b05e519f60028ec712010bee0ff80170a6e3102105c07f1596082c19b843307160e2417d867d0c3e37ec1238e4e9bf7187c71984c91a121a0c31f8dfb030a3b82755c2af1d5537ee0cd82f1022e19fc04380f5094a02f233ece33098e1a4c6fd82470cfa393e17881810962163430e4df190ce37c4480893711e2232c1578e4e9be3219c6f888bd11fe238c1628e4e9be3219c15a86571be2286474388ee9bf73424341861b1bf63b3c25282f113c23b4a77cc51f1a7d3b860c08ed3817a0212379c901126e1bcc46f420b87ba279c1a184c90962007410542fb80fe0f746b282fb0c4613cc22b83891da50bee565807f1dc20624250867f05f53b86565807f07ba3594769838908ae116430d81851d9e0bea769c9e7099210b47694ec99d92140a565cacb05e53b4e22c897909612b2e03f84c71c6612cc1968acb031213dc74b823f0032005444d80171a7e1e8a11fc241047e089a755c9011936237a565cc4315960bc273fc46512350ce676b83389be3189c3f48a190cae393c46542f785ee12c2621c08d03022f4c2584acb80fe1324047808b17a612c409b8b3d0c3e15ba416cd3f126d1e9674b86530ffe1fe439589f318ca1504755866c8673292c50c865315950bde0aa820b830204da03fc07f0672082c17b854b1d9e0cec6bf83410f4a20b478580890c02165410080731cfe140a416c7a51d9e28c41188089040220b23d2c97f046208042ca867d14e90bde3d28d7f05ee0be23d2cd7f0416310c17b8f0b067201fc19686790d0213dc4a587a513ce0e2432f87a30a3e0b4444d87970b62214c2a085790f6237d43588ee085ef082c19c807f0482298c17b4c439afe082c19c807f0ed628c425480870f4602244f386651136310c11787dc988701fc19c820b14621dac04380891afe199444d8043007e))) (q (q (ReplayFast.packedGroup 6 0x314c71689391276359429885330fba260449a85271dde28643e08b0918d612cc1cd8e0c849f24d42ed85271dde213c45a87e90fde28643e08bc313222c246138c6b0afe093c2b1814f077e0af2716cef31aca3a744a48e2c9d3b178c31487e713e619b41688e9c9ed338cc21d4f6786b60caa1d4c4ab095204b41d480729e572d344994f1389660e6c2544ef38bc618046b28e9d95b638b429985310a3a28a43cb4e3582660a9a300c6011de537ae7198dd98876376421a495592aa02226b2c07f0aad1806168860098cb005411b4c5380fe2e72610c09d08bd2f9600c800f17c92d4e21a843b01aa122a56dc135054d29461d7801892e3186c2ab46018c521f9c51f89f30c0118c615382ab04820832300c66d19ce06e4454887910860524499456d91be24dc74488f08a9714c4299803e8817006409984b0870f30844974339858a23ba087c053021d09e646a891703c30754759417d9d66159c1a7890a80ff3c4c0be861f04f23c4c2b681e107ba0ce46b2817d00fe187c62a84c71c6610cc13e8b53070e0cdc15384a5081618c471a8538881704cc09a8deb18763cac37a889b0af2214c3d1433982fa3d9c789417d9e2615b40f083dd081635946c184c7099212cc196833902fa00741908323066e12c409b808d0c023a5c74d8d3f15b50ce6789856d03c20f742058d651b06131c21984b300fe0cb413e854b1d2e319419c880b1d3a2a122a5ce331ed208044b8440b9e260784719856d07ba01fc2a5856b067609540be8a51054e04d4252813318a6102c2fdc1f90549102e2fd83630816396400b8e530bc61f643ed85270ae53dce28f8a769edf0b4c4804b9b97361f6a789cf130add3da62638e3314a214dc153813507113c4e0f084c71c6610b42b684b300fe0cb42a5833f067605f45288e35054e04d43ed8ef71d7e3c4c5cd8a2c94a3294422a4f0b88de242a77bc043007e1162752c8e1126a240c33ecee913262fa22b6c1e1094601fc2b683371ed115b60f0856d0cfa18841ee8b530ada314e310829096a7382c30e467d8cfa07842b6807f0c3e128c15382799dee09e233ec1e1098e07847198f0b066e3dbc26a84b3065a314c7b98e971d363a9433e85e316a62b6a7b9c1e10942252c2cb820102f93dbe0f084a300fe0cec7b4c2a702f93cce47a8be911a515b62b68f0a9e5f19cc30e4f0b83c201fc0be8f0189460a9a77cc1fd055909ee2438df483c309ec19d81e09d5f0b4c47d456d867615b2746c0e30445315630f868695b724544978ded1d5d19f649a890b122e178c2b9cded14ed09ee2b9817d04f601fc332867d1df23bfa33eccc51c1a2ae433e84f71d1a1f4c3f087db0b423b243cb467d998a12bc0968ab9065a2b6c15281fd040601cc00b84f118aa0cf433e4c55868201ca56dccc51c1a13543ed8e0d0fba2b6c3cb4c4f98f2313a2b9c17d00fe19942b986cb046115ce03f817d181a15cc13d8c550c3e3c043e987e114ea1e8c429879698ab01fc0be8c0d18aa3b14706838898ab01fc0be854b1d8a2d722b9ce8b0ae631540be807f054a0a9c100812d1e653c0627c81351b7a3c2a62ace8b02fa3cbc66284af025a3c0403f8c550ae53cce19e80729e5f05f4780807f1df13c060be8e8b1dfe331470687df0fb61e8c1968de69df338d41e8c4a909560f4409680729dab07f40204ec5894e0a9a6b9c951084a35ca62ac33d18a926c62d089b1184d28b67b18a2d18811bce37988de934b0b1461346af8d5e236a149c209055909ee536829304f60a4c0be86651e6601fc21b89a50ae13aa616f8ed4934b034406b8f33067a2694039861f054a18740fe82010a713a361fc8016934b0cf40398e3507110a4e4d2829298ab38d4039410d84fa043413b494d98c2253456b4b6b91aa2dac48b4c5196ca309a300c5931e7a18020beca7102f930867808ed4805b00b447b4b21811e31421c0cf29086d05f60be83810ae119f67528e9b1d423aa21c4c0870112021473d438184f205f433e827902fa0e042598b2117060cb41c44b83925a237c508c5e317e50e265908ef91d890e061c4843710a20cf47468389086e035c03980d1070205f413c8a11170618844d18f2e9707313c6298d0896433da449d417d94e209e40be843304fa2c82179cb9505e6001447a8b8311a12c866f88b950006234448085e31af22a6233fce9b1ed2178c33f880b143233ca3c5cb2b119d05f67b783411d1a15ac2a5827902fa1e2c590893a8f173da43c58003056a326c46748519e5239cc5e9808d1d851e2e468890311c623f42f18e6882fb1e2c0be8487000a30820bec851086e315425580530c3a18e46f8850302fa061c08a8c211d56000c7b44f719936236a5aecf3d10a22d727b7ce8d1e67152c799427b8862190c13d4f69920636044704f338c3a27ee31c827684f309e4746868d15ed09e603f8e8d1ed209e44fd4a8995be238a4fdc61f13ce0d0c747806f07ba381c27c84f71e52319c17d8437167a17e431e868484f33da403f8e8d04f20cb4544890113f624b2544ce8d00fe3da413c832d151212cc77c88fb14aa27144718dd1129a196a544c38904f20cb421b80bf1e6623ec52a88e31ba20b145444f339be23db428f85b11e6509e62b882791202237c5f48f6b85a61cbc3a48e0e84f30cb413c8f6b09663be677c8f6d9b02236213cc61f11f6) (ReplayFast.packedGroup 6 0x11f42f58bb31dd6222a6adce1d0ca52abe00a8aae8593094c3a487cf0ffe2aec58583031b72356c2f382c919ed045e06a828d090e045a7f1cb2305113f8631084791fb13f7e45187b49fbb1de43bb4fd99fb2116a7edc01d01e53f6622b809d1c2d3f5e67388f28bdb242c2f689109fab1cbc58f8a771e650e363118bab0d0e0e3444f4e178952385c258467d81c60a1a1c1c38311ba3f5447f867d12613f562b782bd0a5e085c1c18aa69e6f1dac79b84aa9f9f1efc3e5473d84be0ad41fa82d30e793f2e2e685569c37100c1dc4383870615bc70d84ab0aea3f3c3328fcb14393f4e2b68e3e9fa32fa446d4fcf89560af46134fcd80de0ee27e5c15304f93a260cc88c69c37131c1c14e198a6218722a5c54b0c3934562638f9499e726f433243af811a00741d78137096132b61698988991f03c40074beb87923a2251dc51f11d5273e5f58f7092f3096450c87391c9e345451d432b880e100c19580888d8b023404585fe895b23d447b847f11f90e362038e1a87070e0c2568c8f0bfe022c2ba85d90ade0af41278f95098a25e436283b90a620e3446f89cf12650e36520838c92f3188c4bc4c8f8aea12b41c185d90ade093c046840708063864362c2bd1f2a12c425984c902323b0c09b8439014a118424286270fd21fbc3f88a3f143226445888c8f109622c446f89331236232c5a685271cea073c18684e319ea03840c786c4991f12cc67944ad8ade0e0c12785f90bee14bc2ec8baf095a246c42588811162240444d88df08ca057c12f81d50c5e1fbc3f3899112ce29fc5958287191e184c07382e31f8d12b62b782bd0a5e0e0c65686290fd228642568556995b3f147ca44ad8b3a329c2c18653024e12cc2564383995a0e0c7e4c9330a4e176c51488de870715bc15e83830ae93f1e294852b0d320c344ee844887073f141c18f949e9f3cb47a78086995b093c2b782bd0d261a247d984b31f8a29046794c698a4e31a21c6c4b317b90e0e7e28d2909560e341c18cac9f8b33fc7194cad824e329c4188cad1e493f0e1d988089f83329c5ce4fbf8c461a1c1238c210bd6077470d800e828720fc452814311f53ef67028f0d07e93eee3298657056a2712786c015002e16c43d14af38bfe1a2a4bcc4c5099211dc2f58f0d12f20d6c5794fb994321f0432a8c6917d535163118d449f6f0bbc56d80849f6b0f4c2584fb3895610ec0c08ec29f6302fc7cf43f1949628643e083f09eff0ecc7bf4faf8e5e2fa446e485f8fce259c3f789910fd2075412f885e9ed33da444c4c6181d20c32557c01700321e8a1f8c45318c22b5c2d38aaf00560f240a7821f054a2ac40f6876f0afe0fc42c04fad931e15927d5c01d07713ea648a8f9f11893e9e48d8f9f11953e867d0891685f70bec00c8af29ae7293c12c82af1a0e1e1c0bd8d729f4b23645f488fa984313cc0c28181184212c27d1cbe911b13e864638f9f833232c27cec90111e23e6e15782591331308631185eb18413e661768c0d010d3e5e3f48a1907ea1fa450c895711c53e562558ec308753e4e7b282448adb01b42b64f9189e62eaa7accf59121d00fe076803e9f1f034c6ba422d93222f0c2f38c09045a18320d7c1af1561352e2f386031a9625427c6cf2908753e2621b8f8908693e2e50b84369f13285c7394f8788e622ea531c20114c53e1609a80889f07121421a4c39825a30e46be4f81833a0e42266c4cd0cc5093e127856e9eff20241184e6b826a39aa7bec22f12353dee05680c69beb12146fa4265800e09940d1812293f315144fc8b489ef309041534f7784020aaa7bac4e112093da604d8095113a0d3c1be4e6b819a39aa1bfc04906fd3d9e29a83b510113d6651388f49e2f35f41d685989afb35f403942319c6608c2789c535076a3d9a779c09701320c2237ac0150de93b361f485609c5b0a9c152812d1c593a7606d8100905314d441441d383a617d46044e89879a1502716c20100e536d650c8a4b0b7636d44594d65807600e42b24cdd899608c2656c3ad07c52cce1968b3300fd314e0cb851a984f10d421d8485142d2e8e3e08a1908a63c4c4d9424f9746093a5edccdb0c152e8e3488d2085d71f14407424f85d6093c7ac893885d70bac1278aa79e8e24da4a3c485128d2936230894710cd0bae175824f057a29345ce8ca70b8a15b2538c5290ac129362f18a4d0c52178c5534a4d91a223f44e7c52714510bae127857506d20baa2f5c45f0706116a175cb510c521fbc3f3899113e6259c6568865112a23442f18a2903aa17ac175866b0a520a1c2b3844707e6273a4b2ca1917b608e20b0c6b902c111a6234834f17462cda300c7dd1c66030a2b6c0d71ed1153e0e98cdc857b153c03f424f857a093c653856d025a056c61c82aa8adb0af41278ca70b3a259409e859d0c521fa43f787e71432293c5e189f3099215b430088b5109e221449d88e11d9a23cc12982c516920c0c16e82db0c1a06f41f683c50d8118060968a8509aa18022b6c56d1276196c479456d8ca60b7c2b64965927224dc47785e3127228bc52689568c0312b42c582aa849f38ec15e854f0aea093c2ea806f07aa0f847068dea849f0a54127860112c9093e49c893b11c2093c3144a2f85be24e23eece33095508de17782ed002a0b4417682ef046e1bd47448578857b29c415e41b993e628bc0dc8f16857b)) (q (ReplayFast.packedGroup 6 0x19bc5198654a0af2e8c3da45fb8bf601ca1d4ca31040607e41d48086a0ab14bc1008ca70b31414e11788c4a0a3178c54c504f84ae40d2807c08b011a403a817ced7205d0a4e046898d05de0a4c362504d91e623c411788eaa097210c43c88a90d813de641f8875114a1b02591cb2315092fce7bc82aa81db116c076854a8bdb24242f68bf311a540ee2d388ec969f115c22d903b06ba2d3a824c45708b6027481c50479d8e2fa21ebc397072a0f5c0ce4ff3851a3fca822c6ff038d410e56c89c0a083372428c4b4f8106295e2588b4f09551dd67448cdb0a311c7649488c51212066420d8a568a7f178c542880d163e29821f3c90b118e14fc46d428b97e6236a0d6c60d0c1609441f383a30eea1c7411989af035a0a2a52bc51914ae2c1a81fc7b31dd140f65e18730a077115c22d83252073020c258503788ae02742544b25964a19b281ac57b0cad40ce49988df0bb6401a818ce890d5d40be46c892d1252094c2ed8bfea05b3f9c803502b9d5224ba61ccdbd002e3b6414944cb8996298c3658087010a0be2265c4cb0cca171c61c50278bb6409a3cbc5330a621f6c3f0902b0f2d1756037806d0ba940ae2ed85a1204d40a6039812d0c61409e77487b31615409652182889afb170c6be50238aae01fc2a950219b7a20d41498e52a03f0b0467b416182c21b3a670c2c519c129c616d824b06111ad620d8aff0c1d06f61a98a7080971ad4558804b037a07aa62cc34f18b10e0e16d830c80d3095c0348382a03b13e41778686a037095c37e47e58fca196a385c419097e144c385865a97fb16dc20c84bf0c162ff432d4cbf8d8e2ac43e389730b7e097465f5019832a1452629cc530d35405e12b82df1d0140562ed841b16be26ea809c24b0c193e6617782928bd717ac1498aaf1b7b3e6409a8dbc852704cc14990108bd70bb476c82ef003217aa808c08b09f23edc807c3b508153e662fc82071f3214d41da859aa01b2c7c397825718fe1bf42118425061a1a742b085e50d9d402e3918cb88707095c16f83829efb3df448a46e1833232b43708cb0a0132c0458d8caca00f2c2c3d98b2a8c9b24bc2e0893480d301a46cb40cb8c8a032c3264cbb8c2632ec49d50059936234a801c0150032005c3ec4cb9969209bc0dd8cb887b70f6c0ce500185ae25a27ffc5b5038627027e3c6131f8d0b262d882c8988f14ac6234c2988ca30a209dc01b027514fe238853e9e3f131c78f4dc9812e3722769c5351da5229e31188a69d030a1407480e71d011f8e2a387e29ae700e46b94dcd832e3732105c20b086930e661c80729e3b221c78e4e378c360102034c03900d12a0e2318a8293f700f44fd413b9c6e04ea277c35509dd309e2638c269e3f3c7c6e94e7b803239ea6e4c0251b9138a60ea8e2883af14ac0eb4f0d80323c32428c43310a139d62938e74962709645894add84ae2b727c7c4c91f1d0bde17b876a9e33062478c4e778c3639da718c4631c613f2e2998fca9ba7131c21a43b1811e0ec26d8c3bd1b610c861908dd29ffb1a6c558895103ae25ca614c2d7032230a27fdc4e3032214520ebc5e703ae158a0bbc5e702ee158a7fcc5e512a117c62f881db1d653fde05481f49feb19941ea85d29fe71884240864a9997332c52187a89fe32f244688fef858a075412987f697932f241fa4fed86c21d3a570c42515c13fae2ae828a9fab16743054f818e5e1d244f488de9edb0a3403d4407872e0e646c584071d7a1a2a772ce1907713ade5218cad84be32b272ac8050d6221021c1c6fd02910926124814884eb0e0c13a8af7098e18f421b84ab086a054c03f896110a1386e48a88e711aa399c48b4c2191d6167c47649799616233a321c01d1c3612c2179cd530f96183a13ac2751b5609d41c18c21057a15ac17986431caa3aac7f289790b42176c7724eab91ca3ad475b88ec9cab0e0c61082f318a3187c53a49798c86395415d897911a6235446d8c51137525e615d82590706187c4bc82d11d561a1a4bcc9790e8e32aa755c63d086a10e425980bf0af63d9272acddf11c6233c72a88ec8fef1fdc6f042f3870630842b58fe1070630842b5827505e5308613a8c211b571f244784c219d9609d41c185710906147c2d88b511512287c1fa82b50ffe1cac5998439017e36da3e4ceab1201190e1c1861f184117ae00a87a28baf178c49d438787c2175a13ac383070e0af4321861f0bd6190c1c382bd070638cc67f82750c7e0e2a13ace33070e0af41c18cff098a15ac3218fe10c3e26742b6827501a20bec29883af0aae0d942ce80fd07361f247f289328f93149c63485db0f8619fe58f8fd504f1190e1c18387057a15b42b58fe10f9209dc3218e5f0cfd1f2615e8fc08bd710d47d9863d0d0d0bee0428089010e0bea1c5c61f0f910e1e1c18571070e187c2f5838b1dd61f2662a86831d7a227a1c5c61f13463db4196807f066e0e2c2ce8117129200843d187970f921e4428f854101c6097c0ea8dab0f4d3db630f89a30906251c21a8439009e13140688c4d13f53b2e7b688fa93f7010c0448f80870f27ec76583871fd308bc5c14fe78bc6176c49a49fb8ae20e0c7f3833712920e244fd89a29fcf0e0c2b8848313f610e406889a3189a0e227f2c9cf11f9282e50585609b7303d405e4c219fb218f462a838d17563084453824717c917ae1c186210ae2) (q (ReplayFast.packedGroup 6 0x31cc30f8a751fca149c2ed867f20d50316105868d0c3e13cc27b84f90cee031412089bf1b5509064df80f9048237c4123856b1965091e5a88a89056a0b4c7658c9b0a3e16c44ac882710ba1cf45e487ff015e1cac37e868106261502120c24714ea121c26a88490dba23dc47a89c504811b762438849137e2d4415a870b0e7a1b7408c88e7095e381c6db884d1c163352385c59d1e1a16c44478f2d191a14d43d18e331e111b7642484d507ea1cf44018119162212bc70384b3109a2ca429b85351c161f6435ec0cd08711a0615a82391b6e1cf43ff81412015091e4df8b51090e135475582c51fca16844d28db70ffe200c05f872f162210dc7a48dfd1e6509065e584b30701031630f820b0d1a135427984f709f219dc1238a75091a031448088cb12360b4c0cc8467195a191c80486e10e66099c2128b110a2a29bc6a384c301921b743ca40c590b2208c4f0882f10ca225447b88bd11f6381423381990a3e2a84471870b12b21ffc40282410d021cac54086b1018a030456181bb0a821af44b64aa18906268c46881d51542194c2598efc95431ffc50c8a81155a32024f0c2b51542326c45c4859938a16c44628b9d1229208e65189e1056a2a841fa88c11112208c42c8de3118a22ec3ff82290a3e2cd40dd900c9947268c1b28ca313c323dc47a89e11179328e55088c1117e378c1fa873d100604645888dfd210a279c2574c739d96147c2d8906b07ea0ad43ff8801200a1cbc5e1841b1e9232b4639424789ee13cc26a820b0d1a091c6514cb38906348c19f8a47098a11d40ce838e9947082c3468ade8ebf24041698646848f013c6518ee31dce091c3af4ca3890615ac6918def098a06725ceceb710812b7e76b8adf16833b5c74b903295bf3a5c7f285db200e234445c8aa19caa0fd24f0c46703320d3c20d8c81116f2dc428c468196a21ffc40287230d6241f445b46479202232c4788ccb123509065a887ff100a1c8c3588aa1116d082e105861f048240742668dbd0c8e1a043438685106a135427985d911361bd42bc902104a6214c2f589d320060bce231834f08360bca340c64704160904266861f0d021a0c2fb8fee8d0313dc7f746478c3e082c1208dbd099a407430e8a750a3a2a4c3238685106a176444d86f51e1a401a323cdbd203a1a0432386828d0317642fb906c8c8f0b4427984f71bc6394c37a819901c6094c0ea90250611090657b820b0c3e278430f824115ee37c43e48b510416123416886470906274c3248adf051e03e476585b11cca2c4c7f88141015205a465946478c8e121c3228571057a3f1421a464795ee37c43e48b51051e191c2b882bd1f8a10ec5ce80bf0b3a2d02120caf71f66082c30f89e10d0209040318ca3009d3ece30f8cb509e62eac23c8fbf1fb127863438685106a13e42fc889b0dea360470246818416187c4d18af71d7a0904241864504ea13e434082f113c23bf621a843706e23bf24f0c4c5109a067423a8a6d0721090675e820b0c3e0d9453a820b0c3e15c432282410d060bdc2fc8e8f05e227847d9861d030210bc76942418c3e268c27c868105e2090455a90850573279c15c8596a10b20a45c78086a0ff1bd430e851d022e2c646f1506b91ee234447a8b1911790e2e1fa865b11c50ae64f380930b35082e30f820b011e13dc62a8683080612a42588e33071641ac1508af70571415e74b905712c62d2a82bc279122a415c48b4b4ba00e234a1c5c20b09ee0e2a3d9c7b30045082e30f820b0bfe1a0c3428f9109aa13e400c8015002e394c3ed82f11696121c54b8af71fdd2d2e30f8019002a005c2ed8de315ee038c5a587d913a641b27e6c2851486397258cd07f0c2e20724e7c3290c39090e46288fb0dc2245211fc43b1e5203641948fcc8417187c12186830d0a3e441768af70416121c54b908516a237c405f88510f9210d425982c52069082e30f861d09aa0bb458c8af70c3e416c2e789cf09061914105823f1c65273e28e84d5139d2c6657b861f0c3a147458c89d3139f3b9c7719087048f176c4e742438c3e091c34384f304862bdc243908501a60334324810b152e191430e847520b6173c2b8807f1bd60e44038819ca10b1914666843921124212121c61f0486187283ec2c504d91d7e7738ee3210e149c4e742438bb2091c121875f15ee187c34384f308ea013c3cb85cf2116120c1eb807f072241f421a508b8a3a135415290868ebf187c3af861d0c3e2c644e9851d15ee1a1c27984d5210d422632282bd0871421e7718ee70cff0ad44e7867f0f9e2fbc80249d38ad6274a842c5cf00fd288e27b8a22a10715b40394b5f96be29da840d07f069e184c5fa4c5988ce316283fc34f03aa038c3f58ad49cd3234447e89011cd2238a1d7c3b513a1055625884a902aa0eba83ec3d9033941ee3978abc96ab2d5433550798cae16c47765077922a1ea44625075923a23cc3d488cc8d5704d43558a309f6b07f415546ab9f6a1aaa175c57d05d619b2839c25711d541c6733892ea0df2f6437a506d85de0bb4557889b0dea147c2d89006a0d712c409a90590c393fbe17782ed05a215e444d8fef0de941a61ff838ea0cf414c46550658a4e15fa831c8f31fde2382830c93b11e2237c2eb825720bf0754592505d8032005c00a89a50fb5325e12b8c96a0b714c42998086a0b314c429980889467) (ReplayFast.packedGroup 6 0x243448c901512611ff649688f11b26237a3f2ca1b1c9d1eae49587ab126d06b60d6862f126224ac46e8e6711dd06b63f487ef14962f0c0d647e392662c1449647bf87ea23ec4688d8511c51e4e25984c70f251e5e495893711ba23fc42a88ee8f2b32a446947939d7e3b5c3c9890d12322f2c49b47938c4e1fa450c86530ecb2d1c487470b8b3e2ee2374c2ed1e011abe57488e48cff41041be45a7926224ac2d3893689870b14366402b8cfe1abc29084c300551abe498890b176e236a33fc92b12122edc46c44c38cfe2374413888d11b6233c4cc8de705860f24261879305821a9233fc2530cfe1f3c574890d1b262392015c6af0e16148401586e904a2148433f81bf0f9e2c14574890c8e1724c45a3890a8d5f24ac5a3890880571abc015802913de211a357c6af0dd323745a388d28d5f094c33f879d0f9e3294289851516162ba41f684190322065c43486c08cff1cac51f85430c5207044774643832e0c1a2bdc1991189152e3058b0b14c9142600e81351f6e03d451882c9885e02f2105ca191bf506b65ed860b0c1a25e47a08ba914c904066c583d681db10d421c84c5109a033429a89fa818b13dc27c801880a3082c346861f018a014428481ad09e611e46c1834502022d3c0768b40820324cc2ed890f169a2c7c08041ad84161a3406280510a120b2424181ad1681142630f8dbd13461f8c123889a8593082c3468051121e31044998b1f0bb604063e7802311bd0146062861f00a213cc23c86ef1b060a4c2848101169e35141ad8e6b001e3bdc17683f88203031402884f30dde082c34682930a1211e430f9049206e26fc73584b30a96360c0808dcb017e0b22284c61f1b7a268c123800e85933b5c1644407858a413a164c2c9058a196c12b857a859323ac6ef88e511da2e8c3e68bee82030c7c7474051818a01440808483035b15ac19f8a47196613dc82c813509620f3c83441018c3e014453a810082fb0c340718d89131e088a080c05102023aac12b82c50c3e014c0d68487059216842dc884310f222a448b890b11b60d3c231825303aa1fdc16882db05ba101c56a817d0bb2179434586cf00fa1354623872f1a6d101e12b87b50f7a293c39a86b104de0a1c35780bf10310b2616482531d92242c3748ae8835b06b42d089171216336c20388c70cfe236a0d6c1ad0593190c46a41ad9d92245c4858cdb080e19fc46341018c3e03144ce820b0d1a26fc30e85311f6e1e5c07a8a7280a30144062820b0d1a187c0808dbd13461f8c0d68241058a091c2f58f0d04ae41ba0d6c20b0d1a031430f80510202268c3f18dbd090626fc30e8c4d0a3a1c2c2f580151e1a394c6f186f500661d0c048846701c6075480382c90512179c14382dd0c2e098413187948203120c14a848d1dae04044df85091d2e06b2284ceed205d06b60d688db10a623b20d6c5db200e233c0d682c504ae1422080cb3d0b9e120c0808e6100fe2f5a21ec0bf087906b64598a4b0f9a1eb440087a712ce1efc4e185db134a25345a6897518d2183467d89b51aba239c41582fd06a60d544cb81ac82033b5c30e81011252409c46c4101809e3a5c24181010a720c9c1918eeb072904060cf87e51172235446d819908ce038c3b286e315e204023f2c1d5200e179c2ed884310f222a4463891708ce038c16482870512185c13182dd0f2b0c3460d42c98e5a1cbc52582c9096635b23b2ca4b143235b42598452848f13dc2fb83b31efe12c429a8f8480a3082c34680c50c3e01444df87651346090424380f904ae0b1430f89a30fc636f442b87950b62091c5ec88d28f2b17ac7a088d9106a075416887f6848f118c20d834f0a3e16c43ca896310ba223437a85e50bce257c12384b30fc909063f18dbd048215e429a84f70bee3dfa0acc19b02ae056421b47e3811a40423cac51f04ae2b540e08fde8ecb26fc7558257058a3b5c42b902f17b2190e469901511b5142659f8db6848f16c428f841b0322065c36786b900920df43b28763179a292c4b387cf1ffe14243f142419b7a3edc3e98579026a288a028c0c500a2091c30f8241046201c412a82410c8622e446a88d911a6233c0cc80e30a3e16c412b8fcd12c60b446084643934618746de851d0a6a3edc1b18c3b1ca6378c58c9002848336f427b84f90bd6394c6f1900304821bd2123c61f048e1872028c051018a187c30e82471b7a268c6268fb70c861c2e27b8af50111190e30f8e5320fe400a123c20b0d1a3b5c28e84070bb6091c82b4407918e245c4858b1911b5091e76b851d09aa19e477a83e70bb6422c5a581ed17de3f3c83242418a3e2c62062c20b0d1a187c0628275048203e424389bf0c9637c43e484070dde3f840848dcb067e091a203c2410c3e082c34689bf1be21f2407c82470c8629d47f289a50ffe20043978bc317de3cca120c0c504ea082c346861f048211e43778fe101b6020c70b8b4f095612cc32384071202232c12f82d31f020a12323c52f148d101e1e7861f009e3434196861d0a3a34fc765424184161a3412089011196246c1698cad0c8e1cbc3a48e0f11bd090612084070c87120c06282750c3e348c19f8cb3148e131421c808d1d7a14bc82c8ec30c861a2a36ec2d31c091a063ee8e331f15101e24180c504ea082c346861f009e2b7c20383cf095213140ce8ebd106919fe30987fc8483)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13cc195848b08690e06419890f11320d1e71088f48657008427984f709f2014475f806700563e341d6832b0c4e1fa450c8365105210ec7ce80cd01a63e5c7e080730b3a3c9c7de432b8bf238147cd8578805713e427b84f309aa36f461c80c5002a400c729857911361d0c0488033069e2fb420f82570986106c5a387ef0fce1fc4053814d097e264453f8d53162211246a485e50a32184c0c8802a80cf131c33184c700a213cc75f84f909ee135401081ad06562d4c19683470c4e1f9c4b38f330c4e1fbc3b48f690fe22c443f48a4b070220dc4368e53122a1ab4114841b0a3e22cc8218beb06ea1464110834d00cd0e0631387ef0ed23da4149c97705250d1e15e8cd2865700840d684c709f213dc27984d500a20cac1a3848b06ee21221a3c02100a2135427984f709f219dc0d6832b075a0ed4263834706ee279a1a3c4c71b660334069896100e634243c8432b898e3afc1c0848b01f20cac4348899120a239447a90030c4e0abc12c82290fce1fc461486cd14fe2c446a38d35018e1b5403e85e506aa354a195c4c71e5236cc180c32d046b189c3f787691ed21fcc35887e712ce1fa45278b511e9a0a4c47b88e715ba106c68382d3055e0dd46f082350d990a4e31387e714fe1fbc4c88769069e2fb46a48aab06ea354c05980e90c260fb47d641ad8cf2131c71685c70cc905161a780e317ea0d1c59b86130c2e10942f28565131203de16e898e80572a7c7fe4021835a188c028802b01ee24dc01081451fb223fc23d88c910823ebc3a441dd9e0625f46224145835a03dc0a241ad8056014442a80f78056008402884c7095612a404e8835121a24c42ed841b098e149c456887d1d7e246440c834f137616942d18a0b0f762c7c4eb8b110f9e0dd40098023065a092c6e48b531b6614641808a1709c603e42e8402b81ee00840d6802b098e0144349838c835b00ac26380f7028b00840a24151948206b20a2c62300a21a4c5c482930d0e227c0ee8f110806117c23d903881ef03dc028802b098e3afc25984ac81ef00ac0a2843304fa00ac263805102a20b4417682ef01ed054601584c700a21a4c0a28ebf0966008434486870bb2186c31587e90fde054450c8991057a310475a8b7d0cb505463f789910fd228640a8832b0cae114c776432b922e242c7b98928835b195c3298aa920763bb20a8c91b121e29e4499414580a23afc0158e33098e12cc010869302a20b4417682ef01ee06b40a289490c360caa0a2cebf0aae16740a2432b9d7e2e2430e889f20b206b676b81458c4e1fa43f78a191322194c62040f79d7e03dc31580390fd21fbc3f387f31432293c4c889670d62310475a8ef3058a397412b8abd20ba076c1378c45028a064405383e519c5054601086890d0e2b6c30d82a503f207f419585fe821f2df41fa410d8a66154a015c02109520274255883507520084254805100561a4c086810f1e8a310c178410f8042043401580511d7e12ac08c8b531045043601580510d260ea401084a9095628c40998a510fb2005c2018b890d12186c74c40f78c561fbc3f3899112ce378475a402b80a2008425584a9005609d40d6879310a2333424580f71c7e0544086810e835b279c1fc402b80422bdc0288ebf095612a40968857054a19d430e86650a3a024c2ce8a1d16a6189c3f78991035a176c0154857935a199241ac623206e117c23d80828753023c01084a917a6022c7ca83a908291f4e0c88afe8f272d4c21d8435091603342aa85310a661e463c88f9b0fa51cf6313899b1165164627b812d095e2fcc06283b88057245c4858f4b11b5008602884f3004212cc263802b10aa3afc256c6270fd21fbc50c89911ebd00ae01084a31c6613dc0158ed91df100ae27984f706ca00ac01084a101fa131c27c87d90dd20052010c05109e61e4c0108591065a39cc08c88551d7e28b47f284ad0b421cf2411c4ad0c561fa43f787391322310475a82d31d75164602884f30042208c42a40218f2600ac02884f31d7e3c7c2458835065a0084486891912620d3c20d8abf1375008602884f300561e4c78f848b106a0cec1968d210ce616444ce80208b230144279802b0f263c7c24588351ce604ac71f40218fb61644010483588fe10ea3c9c02b09f213dc27980510f26215441a8cc5067638343ec8203802e080c76c82a48fb31f6c01087d90fc2168480a4855926224dc2d08818906b01443c984f310472d4c75f862b0fde26446208eb504ae0b144cc4793805613cc0288d210ce626743c9832d198a0cec70687db00421f7c2c8c5910fb11e4e21d8435091611fe0698e3e805713cc26a80510f2600ac279805110460cb4739847f106a19cc331447f9d2e3afc23f4835967a33cc6334823805613cc02883f996a63afc41a8627095a1fbc4c88f9b1d6900ae02884f309aa1e4c0288e9709e63afc015867307f20cb4331847f9dae208a1fccebf16a610ec05f866310ad00ae028847f0c3a2154015832307f214e2015c61d10aa08a402884f31d7e13542468b53087602fc01588579dae206431387ef1322310475a8257098500ae015883490ab13e427b80c5002e14e241ac9311256167c40c402b8c9e2d4c75f86270fde264475a82570cca1674015447f89f213dc2798f1905da3b645f08e53002a400c23f87da9047206431387e90fde292c4c88ea69033) (ReplayFast.packedGroup 6 0x4c43ef853709520eb4093807303fe06043448e1f0d25019e01080670a5e043c4af85f71f8638ca087c02100ce14bc0288049121a106c632838d12323afc1b2834f1062043c2648e33194e07ea087c02b028a09d40108051009231942fc8551065624dc29788ff121a12ac7ca8f4f065a3c8c2ce837511de2f3c11c4067828a019c04782e3021d05862d88e6480cf0144024892b0a3e243420d814511fe00ac13a88ad108e0084632838d12320d3c1958067126e12cc2d88d3f16be2f2c329825f065e179427187ff15f22c7c2128fac828b012401080511b7a091c7cc8c64808307fc29b804080cf1dac7478f94809300ac010805102c2051413a80490c463f644d1846100ce189c3f88b1105e20b8c0468265096610b418085d902aa095457d890884ab189c3f48a190fde2f0c513825486031a4c5d542e3804200ac13a86231346019c02882e317c90bc6010802b04ea188c4d180671fb211ec23088cb121e106c178808d04ca12cc5c242f1804200ac13a86231346019c028889b05c71a4c4534067898e3cdc195404980ce0144010802b028a09d40b08ebf021e0124178815f0c4e1fbc3b48f6905c620cc1a342f781c635ec03e83551b110b8e75f82f70a5e225c31387ef0ed23da43f389670fd22864180873b0da2106c6a88375069e0d3403e82e306350c065df88f685ef3afc31387ef0ed23da475f86270fe22c443f789910ed22f0c3f48a1905ee1cec368841b1aa20c0448a85b10c1608b42f2807c8603106c75f873b069e0dd41968b5309662ca426f807d0bce076c2b342f79d7e189c3f789910ed22f0c3f48a4b04ce219447b8301138a23ec1a784df15d208b44e08a5f0d9e08643818cc285e309d47299003069e106c31387e90fde28643b48375065a3e5425986531e1a0556297855480930144010802b00ce051413a82f1021e3afc0b0889b109622c4440890f1236057c20d834f0c4e1fbc3f88769132205545888f6306fa17942f3832d0d9e01f45a986b9096638cc7e2851b042224b428f841715aa2ac40ca804885e3131c669876b1d1e2d4a0a2c06702c200ac010823100e238b41778247028a188c5f24145804200ac11880711c5a0bbc123900314c6006461c809100a23afc31387ef0fce1da44c8896714fe3da47298145153a378a123c5f7076626dc12342658ed612ac1b0817f0e9d030e06184aa84ab106c305859d1a3a27120aac991121e246c1a78a771ee6106c28e89d91259050e11c8b7b0b3a12cc2c9876b09560eb4792410f805600844af83b302aa13141b182551875019e1c083eb00560084028869305e217dc08780670c461a1c17b818506c2280a033c02b07020fac028802105e217642bb848d1d7e189c3f487ef1432293c39c8bc30ed23da40338833121e239447a8f591aa22bbc1578ab31a9e096425986ed0e2612ac132811903e9019e0288ebf00560e0401082f10c4e1fbc3b48f690fd22864087815f0bb209d41f6806707ea3d942ce84b30ed612ac0988085021a16c40a140678c4e1fbc5e187e9143220bc43288f711c6019c5fe84df18621ad21f6c38107d60144122410f805605841c083eb00420bc42fb8275002a381444d90030af22744314846f1b3a16343f48f0d1432043a178c38107d60144349816100561a245d582f11d7e18ac0c087e9095628642598f9287d700ac13a8021098e12ac19581270753258433243818042058402883810bb217dc61c8f990482003c00c801504ae00cc7f690031d7e189c3f787e70ed226444b38a7f1ed2394c4ff8d55037a11a426f8ba087030144010802b046208d43498b890d12186c7bf8236846b131c2e4866482c3014401085f90056022c6de8275071a08d41958ebf04521a4c1c086830d12186c3138ecf0fde16743b48f6907520fb431387e714fe259c3f789910ed22f0c3f48a1907d60fd4417886511ee106c1a784e3176e05140b043ed9d7e189c3f787690fd228641fa830087530144010808b005636f413a832b04890e3601580211b7a09d42fc808b00a23e441958692871701f46a8423580a23afc31387ef0ed23da45e187e9149e286401580211b7a09d42fc808b06561a4c1c086830d122d4430d82d11d9e3d342ce8235048a0fd443288f711c62cbc27184df069e106c574838b15fe0f241ba4235804200ac2fc8051011636f413a832b0d261a0c30d86891d9e167475f83810c4e08d41968f951f2e12cc3b2432b898e34543b58cd31d1d0c0675f88f7069e106c5a3837509660cb45a9412383da048a033c6270fe22c443f38a7f0fde26443f48a19105e219447b88e319d20d3c5f68d531556352465e841b0bca184c21285191a06058c7fe402b80a213cc75f84f706ca1354010802b108e22b44868be1123236f42fc834f08360a4c1ba832d00ce2a9a149c34f0ec6270c53f8d531556352422785e50c26265c2b24067898e36cc6e988291e52122c1d680cd01a6021c4b08f34805701442798ebf09aa019c015830107020e34279805100562d4c1968ebf00ce0c041c084d50c4e1fbc3b48f690c4e1f9c4b387ef0ed20a4c7a4430180a213cc75f84f909ee13540108dbd2006394c1a7841b0c4e2d1c3f784b30ed230945a9402b80a2019c2798ebf09aa0084015838106020cac1c6c4b3168d0c06028806709e63afc010802b07021354180432b80a2)) (q (ReplayFast.packedGroup 6 0x97c07188dd1dd207543f5419580a207b402488ff17c208a443e8847005613cc26a802111de096411f84b31c66131c10889370576091443388c91a3606542854245867e121421c80bf206908fe028893100420cfc27b843b1e520e6c11f801d0772099449b8edf0b4220043e28c68847f008419f8d29090a13dc11f831b1e5e3482024c05109e607b448c8be112620084015833f05da012452689470552232421d82bf017e24dc2d085270bb63e7c37187c1172d012602881ed17c20bb4780804883db0084015833f09e601440f684b3098e091452682a906562524298853317361f82195c5570b3a189c3f48a190ca60b8e19589328553128c262802104fa25245f9842f065d0916154805103da131c25184b3004200ac27c84f709e6135417188670666091431583470fd21fc405f8a191472393c7d3434798ee02f2199c89b0af238146f181990a15091619f905b0c5e1fa450c8bdd04890b8e15481ed098e1314259802100560cfc27984d5090a10e4066832f05c618a43f48a191c9e39fa197c4f909ee031400b89fa85c708a431787e90fde1fc43f98a1913222c443588e4f194a144c499884b123623c448089750826149c6b942a983da13e427b84f30dd20aa42328e52855307b426384f909ee18ac3f48a190dd2226c82e857883db0084015833f09e634a421d8943090a02fc15482bf03da0b8c794432b9236237c480852710bd0b8e1cd832b0c5e3f9429385a105c507b601582a909e6250c15f80211a52121419f8b8f087602fc27c84f7042a0bb476281ec842b394c6f181990c5e292465841ed8c5607b410a432b9236232c7d38a491c5d07b631587f114723e9c1768203054a021c0f680fd068a39e215fc021067e3f4a154c02b00420cfc21d8d29090a285c257839b057e0124154431b867e34a42428dd9047e17542ab42a99f3a0aa42d08b570a4e0b8e7dc87e8809300ac010833f087634a42428a17095e0b8c27c84f70042031400a804907710b8e010833f087634a42428a1713550afe0158021067e10ec6948485142e12bc27b8d210ce6099477242a991da3e6c47e42658b96199210ac7f114723e82015c051005624c44958521057e0cb417182bf198a008419b821500a200ac1548264857f0854028802b17c208a4495893110fa211c27984d5004229344a388c9057e12cc71984c7042224dc22988031622144c28a8195832a063c67b42bf842a00844a3802b00a213cc526843b057e07fc79442bf80a224c42ed843b017e00844a388c91256167c0288be105da13cc48c82a503da066465886e30f82419210ac051005624c44958521042a0cb415f82e38966131c41642bf80a200ac10a8021066e3314154805111fe2144739811911de00846ba81dd91920abc16981dc855313e427b8e0d057d0856028802b125623bc49882150966131c49b82e308a50856028802b125623bc498859f0a42085415482f19dbe0b8e3ff872b17522372154c051126223fc12c84d500423c7c6d98461090a02fc79488c907360abc0cc826f0e4a1c9c52787c516221d1c2be85190c0e0c2a10ac051005624c4154805112562f8417685db00a224dc01083391c7207b410a42bf84061f7a154c05117c20bb40108c27095e267c7fa429f829626e46d84215886a10ec2428a170551043e76b8214805700ac2638ed70966043c19686290fd208565258a190ca63ae2087c02b098e043c0288ed7096613cc26a8021149a251c31387e91432194c5a188ca821f00ac26384f300a212cc037c10f127e3b5c5b4806e821f3b5c31587e91432194c037c10f0ff900ae015806f042a0996428827c84ab06cc30e421580a20084037802b09e610ec7948df503ff0f3c0338145864a31c2093c3c90786144a087c9330a4224b2037c02b09e60084028806f1bd2219c093832d021e13cc028862b1d061fa43f38a4b12ce04fc56c88b2827f3abc83b412780a213cc0108de910ce007427b843b1e520ee41ea86651dae049a098c7e3110224b473188f0824f3e7431587e914321efa037c02b09e60084028806f065a21447398d7518ce219c4de8665021f3a5c76e406f89ee0084024819d0056014421a843b090a3ca41dc832500cf15bc0278392809301bc19e8dd8805713e427b84f3004200ac0628015002e394c55787db10e6167c31387e90fe2292c51c8c5f065a01246fa843b1f62378a024c32d09f213dc00a80211bb201bc2c8402b89f213dc17680490056080c15281f9205100ae02884f3004237d4433802b05da1354246833d087602fc31387f11622329443386270fe228e43f48e971f4e3ea41f88fa080930bb40108049054e04b42fd404980de01c419e82a7026a37aa015c66500a2173c4de8e3b05da13e427b8021005601241dc8e0d0406021a024c33d07aa309c257402b803a0cdc6f58c27133d00860288049028a00ac13a802100ce043c29781270992329c2a941278ed612ac0938131194e04343ef410f80ce057c0288049121a106c0a288ff115a21f4423802b004215dc495851f021e12cc71984c7042224dc2d88d3f0f56194c6ad83330ff2200c2ec85e50bce1cdc588830112a23afc38a869b0a36097c10a82bf027e0a7a087c051009224ac28f8067011a243401580210952099448c810f0bb2160c4b185b10cca24da087c021009200ac3b580510956) (ReplayFast.packedGroup 6 0x375a0d7cb51109622c449689011236232c47882f719f606ba122c2450c4e24ac49b897f0a3e318a122c7e90fde28644c885610a3e090647d886b125908fe0288041018a07c401581f9098a067471980211ece06b210ac72f0445082e48d88cb1d1a23c20ffcc6511362bec55741f180a200ac0628041026e38cc1238c391f3208046f1824118ca394c31682570fce259c34b8988820f031402081370056131c2628e33004201442428439032a09d432381f9033a07c40838623115d07e604683b313a107c613a80bf033a0e3c1a2836708ea0ed440485d90f2e18a40f887ef127e264453041f196a2189c3f487ef149e26442b08a61147607be47d892d05763ce20cac02b0042091c61c8f99032904de01584c7098a38cc0108051011e022c6de85f9033a09d47e28107026e00745c4861b0c46202407a8367094a0b241c741378056023c0458dbd020e008402883af1cc211dc0d6410784ea00842428439071e0e640668107075e19ec1b34041818a00ac010895f0ed612a425583ad03de37d42b68b8f086a350c21d807308c202fc09b81f11f2a010404241f180a204cc10a8c64826f022c6de813683df03140fc41ad86ce019a0c7c8fb02a3231448a814585ee3542076c367071d0316015802109ee13e40a284c5033a3f14076894702a2031400b8015008606b20a8c021128e00ac7e284f709e617e44268475035903b60a280ed00a2054427b8145098a06740c784f30056008443381dd0bf2213423a806683bb13e427b8be1113638142bc8f0d1b3903b6262802b0042121421c80cd065e17e4426853701d905160c784f3005600840ee8df50ada10ec79483ad079e05140398cff035b06b401041dd831e0544028843b017e2a9c5a88f9d0986287a0d6c05100cd063e0a884f909ee13cc26a802b00a236f461c8be1018a226c00a8e5310e61d0c048818f0966132471984a120aa2bec2f5418f805636f431387f114721f9c53f8967004210d421d8485017e378c6258c811962109418c885b06aa063c4c7415189e600ac0108051098e374c6d9848501823ca41bb81fe821f23fc48c86e1119103060d684cc80df1a4c344404998d224ca015c13100a20304010806f067e24ac477893100920bc40288049018223fc477806f10a200ac01084c7095635d408c81dc81830084037833f065a03040a884b3021e26020a8c04901820084037833f065a00ac02884a907362f4c6a28e851d2e3c7476e8e9310c6119415d88f681830084037833f009221441968051098e33346ba846108ee189c3f38e8312ce3bc409f8de71fa101be024802b0042014403781510966132426284c704ea155428e85330a620bec05280c1108e22b449888ef126e23fc76f85db0b420aec3ff8801100626c458f87c5162207bc0f8857d073612c408c80b91e0e10e42308477123233d41868b4c818300ac010806f02a2131402482750aaa14cc264853105f6131c06084b1046e295c1e7838f011a3514242842f1b71030625980b90872118423b862b0fd2286472782e280df0144037892b11de24c410584c700920bc2037c20b098e12cc024802b004209d403783cf094a08dc060838e846f0ffc1928a5680df082c26384b3009200ac01084b100de02e4060843880df012401580510416131c25989d10d8a0c0403740c186d2118424286270fca0302105c02b03f3054401041678d8a060434541519f06030a098c0511c7501260288e3b005600840288049067e059c25984c7026224c449b8b090ffe2c7c77488dc826300ac0248021067e059c7198151087204c41058135019a12c41e783ff009e0e42098c02b0d5605440248021067e059c02884c51c6604c411b82a5040607e40cac01913f50546015804900420cfc0b384c71c66014411f820b02a206542ce8970847f008423b848500361422105c08f00420cfc82c8ed512a9054601084610056012419f816702a212cc4a741959712227c7254151898e3f22024c02b00420da4028848d009224c449585210b3e054449b85db17461f343058413032a12cc25484ab14620e6c09689b30f861cac6d48dd8832b14845848d3f10021f1414f89b282cf12ac518812d1bb10546028892b11de24c42cf8521115a211c01084c70956309c254812d065a2f4c42b83e51a8a0a9448c82d104ae15042ed87a714f6259c1a98e8082630bbc71a40498092131c0988e97065a3b5c2598e850c521fa45258a190a822c244944131832a012426384b300420da40a880c19dae24cc42588b1110224b447888cb0bb611cc31689f113d6379c3f787e70fe2076c2098419132229fc51c8f2b061e0cd43a9875b026201f41ab84250182059a0cac021090a10e4066823f00a200840158049098e065476b84b3048a351410588630c521fa450c865a848b014402484c71dae12cc01585ff1712188c105824509620a9c52b82ef14a1091625281330816005c439420b8c4e082c3f4423f809238cc0f6c1f90829065674b8ed70ff9012601584ab025a12a4518802100a2376477f83d117a63cc40fe808f009238dc5c440498952008451884ab025a376477f8bd31d2e35141f283d103fa0cb415286650c520b442ce87e90fde1f9c525899112ce15047488929107e229443a90731742176c0de402b80420144279802b067e07b4498804911fe06544a388c91232))) (q (q (ReplayFast.packedGroup 6 0x12dc5c04163858a094c6e0830482c30b1416f8aa902922014391872f0d6209b46998d9682bf05940b1828482bb1354010815d127624dc676893282bb00840a8c69115ed05162068302828716b42d786c2827f006400a80170fb504de30d902282631ecc595410f8266295a07bc0ef1b4503062f380c081e707540f440f19d6624ca04fc6c315621a7404f80e71af503b60a38b98818b09442d2860c8183076c604409f80fa25cc0738ce48103066445f406f89c636b2028cc3d15d10106212861701ee3a0201dc41b06962ba43e98518805708dc2584021826201bc020802b0042014404f803b0c46351423b845b01e204fc00a403b804200ec19f802b013e01441968041018203b431487e70102259c7d240c19b7a08fa04fc06f0189020619680ed010218a43f4846514962e4448d4081865a147c39e89ef0b621bca037c03b065a008419f802b09ee010427c80151b7a027c02884f30102219c07686270fce259c060806f0b621d7a040c051004200ec19f809f005613dc02084f9002a17e46de832d1bd2128c426861b010203b406d8b510d261a1431482d119a21f9a04fc02b09ee010427c80151b7a13cc01d802100a2131c6f480f3067e219c263832d013d041e56388bc81e723bc47f891911920b4c665409f95b20302020c02b0082027c12381f8813f0144010803b067e010419b832d0056041c04f8f99010a14dc076810f175e03ca087c02b004200ec19b809f010a041c7cc804100a2043a076c92b126e16c407640f390ce0cf409b821102be0cfc19686270fd21fbc3f38a4b1432293c5e1899112ce29fc07985d9028600e40d7803916a22a247a681d511aa22340a288b882872d44604820b107e229443a818e826f3d443ee410f867e0cf41968f8f00e61e5c31487e91496286407985d9021e02fc6ba84b30482147c2a28a5510d61bca087c6290fd2293c5a8810f03de23aa087c6290fde26443f48a4b16a2147c3c585450d9a295415d86f281e714dc684859d116623ac47d81431259027e0208021026e027c311847701e6116a04fc137020e0144010803b067e0cdc196802b10ce027c0878537002e390c2fc85950b3a0304076410f8f461f7c08787e0826f041c020802100760cdc0158051090a04dc3118ef7002e04fe2fc8b88826f008401d833d1f1e01cc2428051067e041c0208337065a00ac04f8275020200f429b80170f2e07ec314859d0fd2292c45988eb11f624b449f8d9c813f36f461c85eb013e3192083c041018b131c255803b00420cf419f832d00560144033806d025a3e3c34086650b3a11dc43380c111de23fc49582d30189030631387e90fce292c4b388b300df04fc4754067846a01ca020c051004200ec19f802b066e13cc1968041018201bc08387a30fbe019c3f0410f8b621cf2083c4f909ee14dc00b85f910990306028802b00760cb4010833f066e010406084f909ee13cc43381dd0bf2021c796859d01da189c3f48a4b116623ac47d8d9d125901be028802b00760cb4010833f066e010406084f909ee13cc19e84851f1e35d403980bf00de040401e8537002e1e5c0fd86290b3a1fa452588b311d623ec589892c81db23bc47f892b126e3c6c45940c189f213dc2798dbd187217ac5f0809f9136019e2d888730e79010602884f3004200ac01d84f909ee131c060804100ce19dc3314067898e0cb419f8067086e027c1d4406790ce02fc12186650b3a019a04fc337067e0cb42188867013e23bc47f892b0fbe3cb4169859d018b3a1c52588b2813f2d4431387e712ce027c7298de30dba262204fc09f010e081429b859b094e0572037c0510076008419f856e80cf1cf40874041898e0084015833709f213dc27984851f1e258432f807f0cee0404796803c807700ec4a480c500560084020862308ee3c4c4d18ef68083008401d89470056031402084c7098a12cc0288a4d00de09d40fc8155033a03b40ff815f020e17640338345026e24ac49b85b10a3e2dba09bc6270fd21fbc3f38a191322259c53f813680cf05540334137826e159c2b080390ca6185428f89c5107e22940a8413794c224b2083ce331ece0d9c55a838e81db022c1d781ac80df13140158dbd156a065201dc0c5008204dc0158021020e08fc13a81550076188c6a28477191e116a01dc021005603140208107003a07c409b823f04ea03b401d806e81db10bc50b84b107660f3c076403b80a200ac06280410042041c0f88867098e04dc11f80a51c66084425985d90bee091400a803b02be0a7c42388ad11de24dc48c88c912fe0d4c1aa87ff01c6263c10a406f80a200ac06280410042041c0f88867098e04dc11f80a51c6612cc5a8816102be01bc42388ad11de23fc4958937123223244bf82bb0a3e16c43ff88010ff21bec116872f15022cd421181bb02f901be43382a905a201ba0b0c02b047e014400a80f51f8602f430d81190d160b4415488ef11fe24ac0b0893685532d4431387e90fce28644b382a910d6238c47b87a911790aa648d8989119508fe1238f99002907c624286bc820f00ac0628021020e3984230847703e209d40aa8041098a00ac06281071cc21184010847703e207e40ce8051098e12cc11f85d9048a0d14033429f8c4e1fa43f787e71432293c5e1896714fe2d440d7865710d6357441788e311ee22f447d82f7059a) (ReplayFast.packedGroup 6 0x73e09f81718c8209da0adc435086e0f7c2fe4101822619942ce813f0d1a26fc038806d0b9208942e68277054a0aac021804f0c7e190431a81330106374c17c861d1c16023c28e810107ae40ac377834509aa14fc81688e0822704fc34689bf0cba131c5f8898309a2133c10081fd009e09dc53680910c7e190431a81130ab218740468c35064e06746c18391205632441f3815b123a24442cf901482b740ac1238b6b069e17b209fc66302b6131c09f415b8cc2198c00d815b195e30cc05c827c827f19843318bf1044a260a089c13904e902460448087010a00f2021ce3d054900ce64383d6803316c460a4017833211c428d40159212167c485400f807a319437a8113027e396431787e712ce27cc3f78991002e006400a80430e860244019800f03aa0b7c0e682891b2e18541318a85039e19b42b284d5088e05c42fa8e5312a2116434c834908ee400a0e7c5e90be60fcc2b3413f807a3194089862d0fd2293c00c8017002a04fc3d1803d18ca1bd408981cf0af2095c31681c104da1fbc3f38a2512ce07546f082fd03c5073e01e8e3a82df1f9c4b381d50fde26442b18615050e0a0c0b785290ace073c53f8a2508d2038c073830d12e635642a7413f827e226c10b803d058a38ec2bc4217807a31940108019002e00544378e44827f006400a80170dea00f463281130c5e1f9c53f87ef1322085c8018021193e38c47748e53027e0e063118a74833707543368b25101a18543db4145850e0a241318261070500f61c09003002e006400a8043007a0f3c1c090030906006400b80150702400c2b587a30a3e05141f58021033607ec1f687e10d1a2a346fb85fe87e3070445143ed8032005c00a87a3008600f44378f0d1ab6301c69f414587d6008464f83812006066c0fd8017002a0064021803d0bb22a3444d886f07da0f5c2b587a31e1a1bd428f8c151a7e20041968bc3028a0e421f6c3810906400a1f5ce590bc6066c7298e5909c20e04801866b101a1cac1f68b1f07d50fb60cd8e53002e006400a8043007a184c210878d09060f5c2b587a31cf62ccc6e943eb8336394c0de84e10702005c00a801902261d0c048866b09de2034540844b07d6265c2b143eba006005c00c8015008600f428f8aaf0ad60f3e24183d68703066c7298113079e396427085e31bda0e0453b43cf802e005400c841b033607ec72981130042327c26b8e310f0a2a045e1879d0a2612cc43787e10d1a2a3432f85d91fa9066e00b80150032066a1c4cb190c2620720cdc62103350c96270832486e7135c5c0426584ae3f72102c1d504ae038c8408b1b0445066e23c8c78822b0b7c12b82048227044c80182650336188408a419b8226400c2308019002e005463c811588c6394a089c26508c2005c00c8015008600f408981150c7e0f5a08ac113022a099400c8017002a274c3d186f50a3e066c44d83891e1a008464f886f182a34fc400837315a1066e0cd82650032005c00a8113022a274c3d1851f0dea003c02189c91ca607ec2338a8d1bc61764146857904a607040ca419b84ca044c08a86f50032005c00a89d303361e8a08ac26508c2005c00c8015008600f431c83d68227006400b801504ca055c3d186f50226378c08a819b942239620abc1af10410456132801700320054021800f0c3e27242338e528227118400c8017002a00f400781150226055c0cd43938e5e1d24184426598ca0994237900284cb3194230801700320054021800f10e63bdc4e48623079d085e0448087010a0cfc1f58e53042e12cc26384cf193e27ec26b8483090a31945a18de2842f085c19f8043011200f4132819d0a920e4a10bc33f042e172c2ab421781120214043833f07d6394c0218743007a02440ce89fb07261184241848518ca378c0f786f5193e18bc3f787e7132229fc7388a0d13960d4c06e80e10d6625d410b813e87d7350c23b84cf13f50f4603682011c3d0f3e72c8b6d18c90f2655d8a71203e0c2a1dcc43907ba2f8a18dc91b1196119c18d43b397ce097c48043af8c422ce21d6c39f0bde15f21c7c8a1004222d21c6cbe308720d0426942cd88f2188451e8437048a0b3470a84f508ad08de11b8c588027094c20d80470332146c3ce879f03ca2f345e18b0f06fa157c00943858bc6118c2b984e10703184c5d3436580da134a1b1c917118e119c7d043479276136c492431b8636232a0bec42102f90cce63e893a865f246c25b8912863724ec751831b15090cae3758102864b0b7c3378467063720343978a810603306440342fb85be3d5a17bcc6d12750bc643f891285c70ad432c42cd848a10740468e14859324ec2eb866a857f2a1416f907b10190aa63a289f30e921cbc54285a91c490a7e1218e1484eb2fcc73e424f97e60be203fc07f1ba509262598a3c848f3a5c2f186a91531091623c86211ae21bba121c08d030e10746c140b78c4210e473080b7003a1bbc7ae845c8483038c2338a0c847f16cc60042378ec629fc718423586920d344a9421987b2348a10ac4b92031077e4e0860d0a4a08640ef8f4284170e140294205858a09220ffcb6112b507ee27f80210a0507e627d8bb283e325d449841ef8042093a0eecf7d123906be2b58e22835b184c58c419583aa269c595406f8c2e098c130844d00de0c320c7c91d154a188451e82bd0c9505f621f89271922)) (q (ReplayFast.packedGroup 6 0x27cc768455198a21704283454f85be24ea283c1af0d1e274a272cc8908ad0dce0cc88ca81a7119c1b9401181a60042264c44b1556038c45f438385a61c62173c91b059b23dc6c088d4819715242e0850b0b8a329c2ce80cb1c660b340108f04859b008416689030bc60b9c45e8d3913d62ed43f4850716e50b9e01080d3099235d423d8550859b008416688f310c220ac44882e708c213247c342e78c4e2bf43f487e709ca28644f982e707050b3611c87ff147e0b346248626859b2d5c26440cb8b8a329c06580211c66034c2648d75090e11ec4868939070a2462065c0210b82142c2e2859d1c6615e423084350d0234a415e84d517f20b340658a85101a1cbc234854f0f4a3c3a234c46911e915e601085c10a1617142ce8e330f06348c1668021172a348c01085730a9e15422b9c5e31d46246c4878cbb0ae515b61728e648aa3240c47a838511ed153e2f18d2312b6202c4078a19178608e457588e48a93373c653412b82560212065c0cb11e5142e653812d0b8a15242c584b1194e04b45f98c350a16003a2a4c52f1afa3c5a285c52f004220e42e18d131c59132606984c9086d0dc64f383711bb6164a284c2570a3e0fc20f3c1d503cd13ae28f84eb1c02203413082630e5e2c7c1448c6114bd140e35b8721049913fe06983a889f3095c0e08d1689ef0b1412b8b5a89e7062415344ef896634c2273c7530eb21c4c03e897300c226bc26e842918b50e6e03680210d1e192217bce33086a10dc739833d0bf90b860cb8518827f2c1c09f82e0841b3b5c07f85e318460faa07fc0ff126905c616f82c5146504fe26a83451b05036616f88f2818723cc17b895681273324470406d8042131c03680931ba636cc230848709063ca41cd86650b3a030c50e85cd01ae180426a80d9126a2a9407fd015122103662f18a85101620443e08b11190a1dd2061c4c700da024c6d98f290cca0f546e9848701b2285c06184f281b3024c6e9817115ed030e6bb8faa812701b457b8851199a120c31984c70cca024c30e406d898e04fc010806d11da24d40618487199a02fc0698e3f1252036431088db03820b7c12b89fd1409036603684c70186121c21a8ccd01a638fc494832d004224d448b84e11d2e2a14406872b1bfd030e0368021126a04fc0618e8908c211e4241891719b613843d085188187131c7c4406d95ee04fc263802101fe11e4243863309de36cc0618a17164235dc2818d7f09ce0364279806d0546267410644e7898e139a279ccf301b113be07f8483090e118427784c7065a39cc0968e3f13ce12a426a8d610e3903fe27784c7004210d41968e73025a38fc815859f05be22cc07f8ed089df04fc263802111e613bc21a8e73025a38fc49788e11fce399a277c02109062a9448884c715b24052273c021026a28c46bb898b0a05137e5c98518899b1a34265405184a6167c0288ba88997198c261ccd9130512b668788c2894f242c01188da8337233c47985e305be066a252d0671199128e2fb85f9001d02762e0852f013a01ac6b785928943115c22e818718ae140420085928923188453a446988e222f222ac00511a1113e2b4861885b32474210892685ab0b6447c40bd817a0212159c68503121a0a048cb510121054e12986ae808709f415580b902a6010a158c2d505ae0ac4159444d9b3e1f44011444788aa0f442018320883f239c64a84e1004223ca20ac03308ad102e45e88d1002623d2204c18903f50ffe34683f998aa1a14362840903f50cc600b8199092214620ffc1ff0045032e29d857701963474326868e82fb249c233817c85f31794766860a84eb1a64198869a810f021c13e8bf3040e0a9404182ed0c4202e423c8c4d0dde268c627408784ee18841ff820904fa187429a80851e7e02e415382f9001e062413a808685f3188404683f905f10ffe31082a505560f9c0c08083001e0fe627d88a70c82116a1facc9715090fce6e88a5b1b19063e259818f18f90fb65478e3083bf3ffc2da81de87d7243c117890887cf0aac152818105f10f7e39687811e2a3a021ebc9bd0cc10f3e17782ed001d0e5e27e800e871722ec47280178836005a067c0cf01090e0e273838a86cf1dac518808486b323845f48902869312dc6b38c1484db14a46784089925e136c48f408783122f7a042c0850112021c0074255919e07544e642278042244a050c4650a29024639786fd0a3e3e9200fc9bf0202007c30f868d0cc2198c02783e104fa10cc30e8091033a11d41c840919d7a1a142048686803f040413e801f011a3b0c050401f84ee09f406880d704da01c40ce801f0122018c1a48def064e18e430e401f937e007c1b3804f04ee0e441cb84330c7e198a050c27d01ae09b406889bf0202023c1ac8091009e09dc05083cf098e10cc64883830cc2089c31a8254870716742e4902b1d4a14fc6028382879f198c3328d770c7e16742e48c9120563a9429f8c1707072a142f18b6284db260c039826d0cc90d6613e80d706b209dc1a4c3370202018c1ca88770c7e10343308caf0b3a3f9c7528b63153109d622d847d0b0d04064a48100827f040400e801b027e1a342638a311c1a2e3c2658cc4848f119c5c04113918e248423384211701040608986650202073e6e78a1c8203040408981cf0cca091c2e9826d87be10d2123c96101ae10da10bc0d712c1) (q (ReplayFast.packedGroup 6 0x1f9c3f887f31786259c53f8b1117d2090447386231bbe054c0cd847711d615bc20a834504a911b63118bab0d0a0bb41cb438b83aa22ec448882b10c218a47c387ef0fce1fc43f9816f146a28a45e1899112ce2c4447382d30c2a054c2b382870c4617aa0cdc06b1d16334a0a2c01d11e2055c47788cf004223cc2dc8ce7004223cc2dc85d901b2075445d862912d61fbc3f3861516a226444f98967150a159414484d5068a036c07188e708be337430d83d0803b233c0ab88ef117618a400e88e90042066a00ec7e714fe259c47781d5112220ac00e88e708da038c2108b0d01c2051200ec8ef071623bc3f789910fce259c2e580db0c9e075431a82830c2a15941a2845f0c460074479463585a203643118e4a8b970754144828705a2036430a862307163044595438b89aa12dc5a1426b84a63d6a0a9c8bb0332224441588e502a60e2c1e384b904d5113647984731639055e467828f1176055c22684830b96187c31088f3064a239a2e5c8eb03aa20ac430864904a6284447980210d1a23a4478801907e616c44008805037e08b42e5444d919e0a3c0ab88bb11ca0e24473862108f215c4325415783aa22ec448882b10c2055c47280470712239c23c80b7048a036c1298b0f0e0e28944b38e290e960a24143844d05b6098c13082348b7319a406c87108b6f264c4c344eb8cd2066a0e9c1d503a613aa253c8db04a6242c2538ae90bca179c2db85b92095186670a8fdb068610e2309d0510492202a174c6bb05d118062a790608bff40fc7ad45fb8bce3fe22fac82511a917ce2108e028493292c50c85410ca60cb412445eb81b6276a225c88b08ad038621084ed01c2112a07bc623072e351407b800e8bd30f7470545618aca08ec2b044f59c26195a1cbc4fb072d13c625e8c2e803b0074314417f89ea13c4007401d93ea281a00dc01d02fe006a00ec0bb02fe00722e2c5e50c06314c6a54569815a35322acc5e90be637120a4c2df029111a628f8a4b14321e1c6e882690ca910262008408889b0b740c6830881a71084069440b93460212135c04704a6066437585690d6204144f68ac7187e09ac328873e87b7261c30a8b2a843315ac5334107867e0f6c2ac402d805a041c20580638906055c19f856b00c606761cc839507f608640ce440b91a2075447a89bf081611a445e84b3008e0e240cc8b0f11ee1c3c4498be2820f23444718107120608162f185ea820f234447181d5005a008447c82050d1a24047b08253096e279420387ff100a02fc39786b106f2088c083830b00a6036c2438ba4840b187c4688b5103aa00b42f788f5040a23dc1a7844d11fa149c2ed8aa31cd20b441ff444d84a617bc47a802111f2187c47189d512023d843fb82d10d0a176425b844c840b0814243802d0bde23d430f85f50a92229c6268361176611742e284fd007e17e479645f591a223f429385db0261081601685ef11ea187c46888e3117a081447b84791b7517be0d789d28bdb11e460545d58a62021208bc4b7022d17465b88e308b9f222c6c145a9848a10e208bc4d716fe38c2016c8d1005a008447c861f022e23d42b885a90d1a240454484b7137e102a2d4c645196a121c47b82371179045e47d802d0c3e120c2d488bd022e2a5c2f688e31bee175208bc5a9117a23ec468802d004223e430f868d1202175400c8a8903aa1ffc14681e50ba22c3c02281168b5323ec468802d004223e407c85cf0d1a240400c89c503aa16a22e7c02d0bda234407c88fb004223e40ea8df7120200644e285a987e620040df822d0b9d073619680b6805b16a447d88d1005a075447b890309c220bc44a872f163e074c2f781cd01d2039c1868a5e80df01bc143402d920616a401645ef83aa240c17d85ee8b5323ec48188d103aa11e431082fb0b52297c1a28d8308ba135406d85ef9fc62a122d4c7bd13221cd440782890b522a122f6c8fd0bb623ec2cf857911a117ae12b82df20bd13e628f84f88bab2b1448045d188fa192447188fb11a2075450889030d1a24044e283f30af206fc2f389bf0b9f008447c8253105e219445e8019100220142e5cbc30d62064e1818193178d171627d84fd1c09170e6da8df30d81166e2da82c1038629a22c8c6291436256213acd1f0a8615040dd8274828f16d42d986051576051c36040ed84a62aec0a380ed00fa08fc181458d8d1a30da149cd651ff9077e231829280bf017c0ef440b88d2102a020c423008115ce2b9893a8b17095c7e645838c2a311a26fc46709bd0be628f82f88af3147c803418380422d720bec32502f9059e0c18166875b149c1d6413988de28da068c4671f3d02160688084825304a4042412f825e0212066c0cd010904d609a8084817302e404240a5814a021200ec01d0271006e00d8138859317042a489370af2032c2ce858308c211ec23b83730d26243c20d862f0fde1f9c3f88bc313e62c4457582c90a32176426a8baa8b0715e40658ca70b821674297887b067e2ebc48785d705922d8457545798b82246c2a489370af2232c06589250842154471787e714fe312a2bcc5c10a9224dc73f80cb0aa2249448d8421194e18bc3f38a7f1e42121419f887a8aa3249426b891a85930d1c16445498b8231442a4859d0aa215e406c854f0b06255c4008bc30125160e2e08c510b3a152416f8579a0c2418c0cd89570ff2) (ReplayFast.packedGroup 6 0x3acc1168cfb136a031430683110296149427341938826177c3854043972a010c49a86911bed010e34889390086132c49740438aee14ec0c988f307ae198433183e100e6089457b80428327095c31487e70a420a5445a884f110a1bec0c9842915ee249a0c9cde70a4218a43f386fb06261fc458887ef17861fa43e08a4f0b3e2c0c0dd81c30d46003438d8759032606b419a846f1b99064e1e583bd032506b629086c70d861c6c34e831106da064e2c085e103e5063e1998657127503fe066843881130224117834681872c2448b406f8ad6283a023c04700de030c297856b0a0e1704533406f808e120c49788e100de23cc129818680df23844df88cd00de0d6417d8ec680df01bc4df8087018501be4df891d11c224bc45a884f110a233407f893b01c6119c0ea82530b6201bc1f985790f961d140df85e7032503fe023801f8906007a04ec3d9072101be4e1896714fe0304037404791c202744668911008e06b2065c0cb204502764df88f311c2121c0238911123a118c45a884f0186106c129834f030e24bc29785490aae408c1968c9103be0dd203fc4ff086d011e02389bf11e6120447080ff1276030c1298577030e24bc3268cd300fe02720c3c1d50382142468c40ff808e26fc47988e10902244407f892f0382147c0f340ff808e26fc47081d511e610fc07f84b3031e28f45f181098212091207fc257080e2aa405f87ff1b961cbc07f409d8a5e1704310809d0941011e02384910185011e23c862106de011c6c1845d030e38541dc404786de238449788cd1222011c238834506f628f426784c51276249c20d8bd100310dee1a28911119a11c419683dd06f62f8c3b680bf0dd620521b7c39b06de12cc6b18a3c873711e43108d8308ba061c30c436f91c22334488804708e20d1420d837d0ed21e7c1c541e7858a14244fc87090f6a079c1b78b66864f033421b41ad923a11ac0d6891d01c60d3c0ea8bf518361e2430a8735064d0b662ca859908060eda13dc56b067e1524529426b91ae16c441241e18966348a061c8e1018620045e1893500360b64135893a81ff307c12240c385b2030c28388e10036244449a893b0b422bac3e78b1f03c1030e06188cd126a0b6449d85a1003624bc22984b311c210544888483086a0cb46af8c5c8187006c16c893b126a168447080c3073609ec07f862112390e6e146882511e509ee243893505b224ec1cd83af124d030e16c8507126a0b6449d892f08a612cc13d80c285b3129c47089350a4e01b400d84f7123a0b6464884f912220d3c2318b8c89f324d400d84f90ade24bc0d7882102160de227bc52709ee13e429c892f0adf167c2bc45398ad60cfc2f6810b1b9513e64df84f889ef04c448844a78036233447084a7003624d4470804f09ee13e6479810720e113de0808ea4894f244420ac023020a1f520c6c08504f9032607186c315621b6403e8bfb031a098c0648cb0875f168460a4105808e0664238841b1472275c588810519fa005c05f8984864f19f448e42039216005c46340ed88f22f8c2f4843880671a34322401b81da3f9c00d84430d1a32d42ed89171fce006c221861f01da1a3432284831fce176c01980211242231c0f4823711b500ce7f3801b0c3e03b4221868d1529006e1d785db1fce008427c801b1bbe236c10184a680373f9c2ed861f01da006c01988c6803717647f380210bb6248427c861f01da03e419380171216120c02780d3122e26345d7841500360d74708800e875f176c7f243279fce008427c85db0f36286449080190ace0c8c6ef8327028e245a193c0211242135c0894033851a29f200dc01b00421764236868d088613e401988db01da3fcc6ef820389ee101c66b8566806703b42ec846d0d1a110c01084f90c42006c23e84fb131a013c4638033075e0c9c0a382030a71006e27d85d908da19e44c686210b0e11e400d845c89f3176c637432395522694637401b80420a9c101801b01760c8c43d43af91da2aa4401880516221ac42ec82c50332397418582d10c0e1a2c26a851683370a3c50a414783362eba076cfe70bb2187c076868d05662a341d781fb0b1a0b4475e81011bbe176c12b8147130e236a0a3c0ed0bb23f9c2c6861f0d1a0acc54683af03f63af40808ddf00da0b442ed891712421084454884310f2179c1f284d50e661cbc3bc87491c12242c2b788db028e13e21d7c0ed0bb23f9c2c682d10d1a11b401685cb0bb616e41d782af11d9172e2ed88db208e231a2dcc5db1ee104462438159019a04422b7c56b0acf176c49440ed81da110c0f48fe70042176c46d8c6f089a231c25389bf11d9129e46d825315520b14400880517861ac418581970322129a226c471002507a62ed890a81db15ac76b84430bc617642ed89350bce179446d856b1252008449080190ffe1cac3fa88050d6220045e18b1f03ca31bc74b8d3f065a187c454884310f207542b283450606094c07681e9081a0b4402286850c7a0e42221c5db12650e2e00b891085970b2c5f984ab095e100400742cb8266262a12ac2cb177a110a0cdc15304f9001e06380071fed041e19f856b09060e641ca83fb020d055e1a7846b1901054e29985d4828b09f44c184d1143a10cc2ab8fcb0ba9007645d815711de0514474844d028a23a400e88f1119e055c477804f11760e2c7c3862d0fde))))) (q (q (q (ReplayFast.packedGroup 6 0x25ca0b0c03500aa25420adc03500aa1b3a03ec055006a01f209bc03500aa1a9a097c0550d4904b602a86c680c30154030412b80aa1b0a08cc0550d35032e02a8ab0812701543594085806a1a52033c055131d000e310861f008e000c0d78483010a019c4df8093039a0772049c4c70cca085c666408f864a22ea033c003035e187c02380670966131c7f4812e80cf18840018483011e02140d7861f008e189421b80bf0126019c17d8ed109d600b430f880d10161cbc7d1850908a9019e0c380668127015401a81dd209a2e0c27082bf00020452047c4c5148902160018621035e021430f8047011e12cc4438a91150a3a7c5458b6a811f120c17b8435086e39cc19b8851017207f40b04085800601b43108483035e187c0238ea3125a3bec335880b010a23c428488de810b26fc18d40038c42187c30d816b019601b404780930b3a089474d800304ee09f431c855506760212001c01b0c3e011c3108ec102320aac016895b0006202a08cc6210c3e3b040238119025615b4016412b8c42187c7608047054a0b440dc87f912ad024e09b816a811f05ac30d902302d6032c0e786211c6601b42ce81df1ce60d0419d815b00e6121c095812d011e2f4c049408f8c3e011c01682e516a20464310861b011e083c0da831b039639947eb8b2483bf05ac719861b086a18dc2aa41cf9c6604dc0e784af1ce60f5484141cf9c66056c31d82768197032c0b5418d8f6a09e20c1c325117d055e58f8a8102ae3dcc462416b8306187c31081dd041a060c30f862103ba011c1f5818d02d6121c0e6c3250949063630f804709c212cc542881116222ca20b5c1830c42187c30d843506e2279c0b541838c3601b42638af70c66374c4f38183095e17240ad4187898e073a042c08510a2058630f861b12f60f9a097c055006a23ac839883f11b20584496412593e6259c5428358822f13bc5ac40398d0a2eac7678396806f268c30e8535031900d642e8039006a00dc58787071386259c7138d6481e714cc29880fe81af0bbc15382a5024a258410080b79306199204dc209040204bc09283ab00e5026604583e6812f249446580d31235013602a8025056e013204ac055004a00d4360405580aa223203cc5db13d501de094807280eb178c3884055813202540798055115a01665128ace80ab045c458805511420e3c03684c703be0ddc452405580aa226408b88b10132026c02c89bf111208dc44e844d020a12cc3ea8be30c1e035c1d4801a80b3224402c8117116202642438205030e22d426688a480b3015444c8095012e22242388237113a11e405b81cd048a1db406d832a80ab045c4588239116a015400d80578d1a37da02ac117116208e445a868d00ea01dc02b807900aa01646ae87cf163e17bc5968f788473045c45885e31aba1f2c4f981df114a120c40b8b751141077e2f18d5d17161f3a08bc239113a045c32781df11420e3c010822f0a0e22920efc099012e026c25b84d70fda16742d085b1059622a208bc239113a095444880971132077c1c28117071d08e611c82ba85972294297821883bf077c44c42bb8c42026404b809b0e921e743e7860f0bb2178c45a838f096e145c26a868b05a20c2212ac099013608e43e787ff0c1e178c543838e839b34ac0e68f688473079404c809501e5088619b843483bf11c44df8888839f04b41654007800e1c120d6c51f1229048e43e884712a5001e50c82390b42001a005c0bf133202b4196833f086e031c483846101f234e424587ef087e1da4215800b173e071a003ca190042073c61882bb0cae06b44418921000e14bc41d8a190576195c11c83cd0b3a077c39c8a4f04b2271c1378965044202b41a0833b15620b643768122800f06b40108a190576195c44181cf124214bc618883b0006322c11c83cd03be1ce452782590f0e271c137896504aa0694196833f0d8e1b0c483871b0db218a420d846f13be001a0d6ca1912b106961108e570349000e00181ad14322aa418983110c9e11e4243832f173a230a189c4b7170d0c465278a1905760964137843d0cad079e05f843683bf073c001838e839f286468541a58a7a06920dfc313062906b60108046831f011c49c416d88261364289409d88ee39b46a1843910f6013c042807306b602720a8c3110749024e55c81fb0951010e0218093122205440b6818f125e0cfc497893b127218ac3f48a19182a249c0f7895711e6194c259843b02a615520c7c043127624e471d81ac82db24ec49c846108e605b4466818f125e06b46fa84b316d106b62c888f2831f0cfc6948e6d09662ec447941518126010c49d8eef127616c4497852f122224ec2d8892f0b3a2dda049c043127624e41b4846f0c4e1fc45888151125e024c2ce8eef0a5e063c47990230aae0ccc5a3838b192223345368e6e831f24e423786270fd2286449d82c52046063a065c52f0195024e49c846f0c4e1fbc5e183690125054649c846f0086189c3f78bc306d224ec2d88092808724e40a889110d22010c0d68b150fde2f0c6fb89350b3e024a0d6c92f028a073c333415180861a440a8892f067e051421d80d7143a199a0a8c15100861a4449c8df718f614ec49c8edb065a06b4239816d1cda23320d6c53b1db624d449c892706d2189c0c987e90fde1df43e08991178624d4290859f116a213c4428fe718d6) (ReplayFast.packedGroup 6 0x7fc023868d124a0b1441d80f90332045c48982f108ce162c16d82dd05aa195c1918d0312ae30c425f852f039e167408c8219039a0584483851906961e745408d8885ab07fc02381ef0d1a249440286b119c2235a08bc1ff008e07bc346892508f2045c58882050ffe1c8c5ac80bf086e0de42598017120d08161c08322822f0b144018727022e195a0ffc1ef03fe19a434741ff840a040416a81ff1226297440986b111ae0d1e4f489bf118507fe1028101005a235c1a3890703fe124400d4347828a348a102c8e9040a235a0f7c1ef0667011c179c2df0bc619b4406872f163e0f6c46b42b593d20ccc3a241ef83de2484293801f00360ad41a382d111ae0ccc0988745120e27a425642b583de006c490852700de241c09888d683df1524297801f056a00e42fc839703dd0ad64ea8925003e0bcc3418c550bee0434177802d056a326c46b42f38a92244c4ea89250a5e007c26a83990bb217bc4838463069e106c1798d5304a609443cc876319d219fa1ccc6850812164a1cac8b71c110e3e4b588d68717135c461429f917e2e744824245853e09121bdc5d11b3d04fe3e787cb163e27cc09f436f867e0e541cc83fb08ea291a121c24304890d965f18a3d017e3a74122435991da377c2ff4347803e0fe2198c01f13390ca63b780ca857b04b43e385be856716dc77442918d1a07bc1cb846d05da26a20cdc291033507ee00f83ff0d1a043444f82b283df007c2e786ee8313106c198417f89f635120aec07106c904ce5f787d1002d043e32e8f5312c1023e04788e6821b007c0fd800f15963152083c539020d0356192824711e612dc01088e881330cfc035408d832208e2015c33d1a85000e0108133021a02340f78003054e06240c284ab096200ac25984c7065209f430e842f01aa007c22c831b110e026449c81af1759000e0f781330006193c263806d02ba12aa001c13309e604cc0878003011a273c258410f804207bc08681330116043c0bf84ab005612cc15382d1030a11642308ed71bf22d144fb41ef811a403c1da8ab91c6608046c8410f80420434099810f054e062425584b301323a8c0f74099948202620f7c54f123624ec660866e821f24e40d789370b4e28bc19c8a328133221c329408d82660084046810f0fba080404c410f831238d2046c08d186a043a086c1ef021a38d20f7c003026607bc53a8c43054d07be09982a7000604cc046818909563f1470c810e821b06241a381ef0266061415e8c430676142c08680bc868f04cc0c484ab086607be0f7808d0aaa0554298810e856f179c80941df826a12ba0e9c5af0b5a032a0d7c9191d2a135c0108922834b127c24e81b1097204aa0becc0f03be29820abc6150fce259c0b7820d185a056a00fc01f02fa055c00189250842187c023854f1506243c545880d056e06bc0d2417d82ae187c02382df151620344058a81163e286415b817d096e2aa44158e3111ca06bc47581d3119d05f615b817d090e187c0018047107623a4554843d02290ade4df817d8c3e188400f831b02ae000c0be861f0c42007c18d81570006011c461842105be2a0c0c181af20a5055e0ab8621003e246c30f8003065e32440238a851016286455489bf11cd055e31088c1003e187c0238003065e32440ee81570a0e24120abc5e314b220f2042c18702b5007e00f825f005a040412b861f09d6011a00fc61f0c42000c6488047150a021431089bf101e2f0c30f80031922011c00f85e301d62bac56c881116222034259814502ae095600b88c081d7060c482401f8c4206bc00f40858c3e18840018c91008e2a1440986b1101e2f0c405877d101a1c8c32780eb0dfa021441b8913035a239c136852b0a3e178c16f81af05fe0d044828aeb056e0f0425a8498810b187c02382df0c3e18840018c91008e2a1440680eb10261ac437e8a810c3e18840018c91008e189412a808500020afa042c6fd0e5e1c8c30f8621000632440428a810e5e14ac294816b01ce3fac22842558c3e18840018c91147606bc70488e4810b1ea414280e70daa0bfc1a080c704e2261c04240eb950a204c358881116222034397872310160cdc0758421084a108c41d82df04362af412a85e303b2111422082ff0682104c0b580cb1b860efc1fb40eb906e244c136842905be086c55e85e303b20bfc0b581cb0dbe0d040658419096a327463a819101d50d061618642866f239c21088e88667270c4b383da865705ac065428980fa032a0d2c92d124a23c428f84212035048e071828880ab0154091414980aa069201ac03500aa052218ac055006a17120e9c05503a5032602a803501910c4e01a80550bf50c4601a805509cd09d602a803504e90c3602a80350b85017e02a805e856300d4158423f80aa08fa17bc05507bd08d601a8055046905be01a805502dd0b9601a83c8822b00d402a811480830154020409f806a015404f403b80aa00d401d414380aa050a16cc0551d010b2e01a8ae0857700d465c429380aa0a4a15bc055006a32fa025c0550095095602a901680d300d402a8068847300d402a8afe844b015401a8fc6842f00d402a8cb6841f015439f41b1806a06c2106c0350b0507f602a803517f5077e02a830c839f00d467b41cd806a01544ee400d806a00320e5c0350d4106e601a8698836b00d402a8cde830f00d434e416b806a)) (q (ReplayFast.packedGroup 6 0x7c2eb88df004604fc53a893280e3004c038868f00dd01c6009801f00e23db430040718636004e010801300e2048c0f080c9012e01ee00f807b09120cfc1b7810b0871048e03880c900262cc423e833f148e10e40798153051d021e1db859680e3004c241801f0192192c091892d1682008400888df00e20a3c043813082470324009801f0912192c146812282ab2adc5218aec822f1ed43e68a61181e0be40dc893c81df147c3c386f911561ddc1b587b50f9a1f14116830f0ef6303c17c80c5025d0326009856b1682004c46f81d50ad624b401080111096045c2a8891b084203bc4658373012e0904071846709be12e41e287850f12104c51289910dd61cd412680c104460322077c0130ad6048c0778944822f03bc009856b022e2514091413183aa00b47b583b28247237c12981d5125a147c42588f10de6095c0ca8d8d0a0617943848707144a28045258a4f1386259c3a58b3b169209c42b28223157616cc161830f014e0a4a08bc01308fa237c12981d50ad624b41b98117010e23c43798d8d0a121c2208bc02d07660b4c1c940ef8026237c12981d50ad624b400f863f01de045c54988cb06e6048c2ec85f9056a0e5c0aa41238d0a11b416883930765045e46f82530a3e23c437987c9032a176423640ef8026237c0ea856b125a147c010801112361084038828d11e21bcc12b844f1b1901c648d84210aa2237c0ea884b11960a3c1b980970482119c13384df09720f143c28789082628944c886eb0e6a093406080c88027004c03889330a4e006c487813111bd01c608b812300a7014c07685350a6e0332029c05306e2090c25140538042014c51e807107a60e1c2c98f3d0bee0e5c00780ef0ddd048e1c08117890e243c0108011123638c43c28a810ed21e745e08d9f065a397a009c8df11960dcc4878471083600840088013046e12cc48d8365147a1b9c1968f54820b24dc49885270bb626c2031c105002212dc08b87ff0f3a04140088aa9083e077400c80631941045e082801109ae043408282530c9e0cbc0ce85d9022e107c1628aa9100220145e186b10c1e14341854117838204140ce85d90022136426e864f065e045c29d8b1f03ca0434129826702460b1c0ea8c0f05b6078c0e4870102c1048e1298123158e39220e0c19d0bb22c7c39783db021906760828c91021a193c19784d5003e1a2c1688163083e045c09189e91c91048e3a68b1100c7018c4df82551209045e0828c91021a094c00f84d5194216c408b8653100220145e186b116160c0c2ec868b05a214341844117821a04140088c911942214c20f85b10e56151c397801f0c9e135419784bb097a06742ec868b05a2045c082801109d213b416380cb00fa26fc11d8122833b0414008864f065e13a427684bd09760434429841f04a61dfc16380cb00fa26fc0e882db0247048c1c54105820a193c010868e82ab0b4462a41339b0200b2086c1dd11a904160ee82cd03fe067400f84d5021a00840238645020a08144d18367085a05547504105821a0084023801f0c8a120c7ba801f0c8a077469785dd05be19b4408810511a9043600f84d519220734343868305de04342fb82050022007c0ee84b7038219142f78d2f02662412102c1dd122d07fe2ce819d0b4216c40ee89171a3a24520eec4e109ae011c0108010833b007c0ce804709c207742d085b1122e29d474f41dd808e138432781dd0bc6011c270864f0a0e24142a588d50bea1f5420f81051c9106760ce80210022135c16641ef9c3a0b8a0e6c01f0d7d0676010801109ae007c26a86870d060bbc2ec810d0bee245c2d08527033a24142b581c1922a15e446a419d826223520c5c7e90fce09b44b382d8828f0d7c60140c388ca030a09dc4cf1306131c09d8fb481871894433894108c2030c54e88628187095c061891511aa051c0e080bf0c12073448d8ccd031610dc0ce898309a214746888961088e0abc47b41cd8186235448a81c1058a18220dbc91b122a077400c8226833b396c314418b84ae030c48a8439017e051e46a81c10e5209c2061c33f1a5221ec25980f30c521fa450c8557143a329c061891a825f176c634906519f61834188814a81a30c4c3dc401181a2249409789210022247c46b801b1cce23a4080802d0b3e094c30687d70d620b4c1a3412f8666034402b892481a3235c008891f10a623a40688037803e00da068c011123e16c446b89210036148409788e916161f3c3e686e504ee0a3412488c304fa244c05f80d0825f006c008826b123d045e2d88253103d031e00f861c813f28f41228be280a711e451e887b09a5004600f8625002223a402989070ad63db40278bc5067e0672029c01111d226fc46188d703fe011c1c48147122500460f781ff008e1a3449282c5022e230c04f891311ae094c10287ff100a1c8c3588b59061602fc0c5801f0902041c6e5838d133a014c19d803f0021027e0f781ff008e1a3449280c70ffe1c8c5ac80bf025e027c1bc8d2c825f07bc0ff80470d1a249406387ff0e462d6405f8803162220045e1801f06f2235c483816300462ca416885d91b49027e06387ff0e46045c12b81ef03fe011c3468925107612fc26088d70d6e027a063c1ef03fe011c3468925003e29d4191409f825e1b6c12b82c50e461cbc5408b59169231fc06381b7001202b404f411783de) (q (ReplayFast.packedGroup 6 0x11e421c803f003e066a05cc0b908f2007c377845d017a1014066815306c102e623c8331017202ec02085a8819f167c46d40af84ae0aea044c8870051021e25b80030036018c04385a10226245a043c0290f9a152a041c8b904822352040c47903a610e41a1831f073501c628985150836020200ec257150a0afc1fa8b27101a202c00081ab0e461df424d8499015e05a418e81870de201c409181208007000c041801f1581000e04182a7010e007c0418c0d0c3a147453a8c4d000600241008129017201cc13e81d30112260c1ee801300c610e42308483090e0072044c01f0106303430e8c4d0172021c100812900e6074c53a827d0b1214740018009034e10dc33284610906004c031801d8216007421082650991000e1038201000608c4719800f080231340ef40878106303400f8087189a02e415640878112021c1f083d30b2d021e04180891bba021a044c01f086e10ec2418a750571021e04186cb00e5020e00f80830542060462680cf026a02e40948a7503920354044805712c2133c68980868113020c15080cf003e313405c8a750302072406a8129026a022426983a71c56165a06ac4370876120c15c408981060a8400f8c4d019e04d405c81810392004c53a803d008e03542cb859d04fa4134044817081ab0edc19083d30875033e00f89a2810725bc041408f91ca008c4674083803e3134041403d85de0bb401e4083803e18744d0801f0c3a29d401b81bf00120b4404182ef05da003c02b8013011e19e425b8013019e02fc79f80cd080e1bbc473841f066e035445d40cf8026147405e80db01ea05fc076408f8106015c00982ef05da003c0ff801f0c3a147453a803705a211b434183fd055608042c4808f0966033c05e80db01eb03d424380ff065a34fc5ea88ea819f007c066842f1b75023e00f81a701ea02f4067807307c610c46dd4083803e187468980831eee260c5f9800f030a3b4c06783a88107344c00f8037037e0b440098205011e11e417a8082811f0024023806303d612dc554808e840b033405e8185049d07fe00f861d0b1e0aaa0e9c479077107262518dbe837f000c010824e834f121c193402994323052013c027005209ca0b2c80f1786152a0a6c239061629c41608288829300b447f414387420e74195409b9306026a098c5e12025049e537851501960534091c2c304dd035e28982e117d6032a068c25302ee0c2c0b28197039e0342059c41b00f102ae2f28cc680130bcc00440a58156048a020c4771a79004601f881a8013002410c400b824e0cd2004c011124620ec00580090c52176c2d2859f0b461fbc3f38bc31322259c5a682571c820c642f88ee9181e010405980ad157a1b3416e82c305fa073c307404182d61bfc06581c705861822004c2570022248c41d86291c82176c03c80410fd21fbc20c8413001202b43e08bc30d9a31a406282c3046d010629386290bb601e43f487ef0832104c3e0899118d215fc5a68975062e0e8c0d3813080170044491820511f2249c41d8921028618a43f487ef0fce1fc43f98a4f1786259c58886b1056e002c16882ed05de0d0464f83e504ae2af46f082ff03b2029406b87870082244c311814914ea247a0a4c787149615040df81fe81af14a42ad816b0c16106406540a58c521f9c05980e50df6073c2ad89ea8017249c0088923040a23e400589251242050c31487ef17860adc3f88b1113221fa4525883b181a035c0e982c1058607242e085c70b92247c28f85410a860be419682690f0e06fc0ff8425014a244c29a8147131a052464f843b040e17f415141ff8a3e150c0dd854104ea05ac00681610dee032c23284e3024d074e12b8011124618a43f48a4b0022248c10288f902920ddc4cc891f065a22ca0a1c00b0285035e10280d711f1050e2ce8921124a050c0e440d781ae128a0e4c20511f207063328149854a08044c141438022248c1688257071d002e008892310760b14005814308de18ac2c287fb0fd21fbc3f984c1097e28645e189910d62340c2c8841b023207243dc8609029207020a1c9210022248c48381ff0fd228644ab859d16f2164448f400b83fe1fa450c8aa9107630c44ab85af02861c0c36c81d3058a08ec2598a4f0fce149c48f82c50022248c12b860916b2002c37d423b95ae286c0ff422185961bfa09dc4d10275079e20885e50c15026e11081e680ef081c100809b001e0e9c1d88076846f0ca41d14219843223a2113c2dd02c108660088e3a840b0b4c0ff87f30d6232ac46b41ff802218a449141eb8ffe1fe439789f30cde41d20f3c435086e0cf4067807282a7007c4108483051e18740a98d3c83c711fc21b41e198d20eb41d0812e83a3235c01088e0839b076c16d828282bf1fcc35887e712ce0b740af8306839318141898165860a059418541c195de158c09581a11b8d0096012802903d5067616f819d0a0a2a120cec80d102628fc358862b0a1e0c1a06fc0df03f9053e288830b029e0b920cac5f9072d028626b80a0828311dc6944083801e140422d808317e504fe0f381148263061c3b94123814e0a12085c8e7122a214c46a40c9870622e2054c56b04f6006c12b8aa90ffe200437e8bc30a3a149c2a988db0b3a2c2a04bd079182901c605481410241004e009893b1706004c04b80711236243c2318572812f01c448780131276) (ReplayFast.packedGroup 6 0x17e24683b68013131c004405b84260c42025c05b00bd0096012804a81df11c40c440ed88c60e5201cc623007103ae29a814681ab188c2724077841201da067c9ff00f500ae267802a819b3c2c03640c982f20522063c6d100f500060008eac817b00040d740bb8002041202ac00100a902e60008cf8816300040f840a98002392a053c001145d027e0008338813b00046fc409180023d1a046c0011d7d022e0008bf8810f000443340818002237203dc001108d01be000869080db00044984069800224da031c0010d25013e000890c808f000448c4043800223ba01ec001119100de000857480670004495402d896e23c2010cc93084202c469287770ef6126a00fc57b0a3500763c3826d130e10a40b58d8e80331fa412b818b035a1e1a009c001163e28fc31481f0801b03040be4005800238ea001c043000300740068005000600b401080090032004c6f882e71ec2018c25b800708422e741f68747000202a43ca4019807a0016001802d003e10fc00c8004803f00340198a13051e03e4037801d000600b4169802100122d440008013003e233c1598df711d9007e23e801d001a00cc509828f01ee022c0ac822901f201bc65a8003005a0b4c010800916a2007c1578c9b104e236428f803701b6206c1a2820b06b6375408880bf033e09bc392871f13221cdc37d8a61053a17940da40378a3e0abc1698abd02aa1cb40cb8a4f0f0e09b421482ba80030034001802d05a62d443128f61096e279450f8bd509ea326c20387ff0002029c0cb88d90e46024421382ba8067003400e8003005a0b4c010800908fa2d443468013009e37c47b084b7206a041c0b180bf11b210e428f8e508053085c0294005801a001200ec00d00060014016400d937e003200dc0210011003600e8013006e000c016801b001a011c01482fb04be2c9415481d5108222e2014c01d001a01a4009400d803a00340098021001212dc001802d003210fc0ee83ed053d00760068037003a00cc014401d800600b412f803700da0024006801b008e0bec26d8b25003a04940ea809f0f3222e446984b3002d00360a9807b001a002203dc037000600b400f802100da011c2418013110e0bec03d825f1c9a2812006c003005a097c01b8e9706d2020441388d91172236c169801b0b3e26540ec85f301de109c214800d022e1d6452587c10a82052c1b64081800600b41698003005a097c01b89870e62264474b801b165501ee001801300d2008400484b700f61ffc7dd407b800600b43978a8117d2020a034c063003b011c00182fb1646007202bc1970119014e0d284b50939013e00984b7000600b406482e9144d00f63468df7005100ce21f8018803b000c016825f130e2a6c6828f4880330064019801d11a900ce00c804f11a611e400f803d0d1a00cc5098571098611e421b8a3d0212027a01ec0210012004c25b80130036000c01688db083600f2027c01911a900f62d081ee8053000c00f80288033000c00c801d00ae0b9a00ec38108f2007c2b88033142a014c040828f189a102a00cc003003e0064009801d00530ffc75e81fa803b006c001802d003a3f44485903d0045007600f847903aa000c016825f1d661ef439a828701b639dc30e40198266000e001801b003a147c29d803d00323b5c03681010012386c610842104ae282406740198006006c001801d0a3e00f42bc810d11aa236c4138963009e004c11781d1084200640148349096e03bc40087f90f9a0e7c1d08d3f04c21f14116875115de04ba027c003003a147c01e857911aa258c41388db00da040400488cf0842095c077401d8c4a00740c78021001200f4001801b00d2004c02789170b4200a40c6404f8c4a00740c78021001210840348013013a00f403184b701a60fb403d80b9010e013c241856b06dd02e61298625003a063c010800900d2004c25b809d000626fc1ac8ee10152242a03dc03d11a622e42b5807a813b000c04e4069807a000c00f810107fe1a3416884cb125241cc15988d8803b00f400182df1da2203458f801b04f2189414a800300d2004c0368009007a0b7c768880b0cd2324421080bb003a12cc12b880f1786006c05c8d571252348c5ed40bb820213aa05cc10109d61674001806d0012108401e866919220a543128d27003901a616f80bd101a202c40987230e5e286435880bb0172031c12b8aa9058a35e46f08ccf00ca0bfc25980fb03b201a40e3813f044234ba063c0031b5d02e605d8003110e26fc0a980bd101a000c4df8b1f007a006c13c806301d6118c05c40bb80063aa405e880b1432255c2f1880d163e02ec58f872f05be0f6c46740bb807a000c4df815304f20c940c18a79017502f601e8063150902ee4df88c681732a0439782df09920c0430b8987117100f605c8003003600f4009810100da002400f80bb008e136c275828b16ea14fc15f859f0bd6059205dc03d0522004a05cc0b9000600f40098291205500f600180b9018e0084004803d013b24a405d88d8807b000c05c8e97110e09243e680c70042002432784790036007c25b8c150ffe1cac2a0832d147a10e40ae80bf080e03340bf803d12f200845d7809d036602f2066c8870a95031e00180b9110e3a5c0238613205502f615681671bc902ee1d78b651dd102e605c8531018d02e600f899d01723cfc13e80b91e7e)))) (q (q (ReplayFast.packedGroup 6 0x38c41a7851f06f603b43c08b8d096a292c2f385e51ffe0162006cc7f01ce01f400640298b662b8a004c001001202e441f89090052245205cc005000218a43f480091496023400e870d0c521fc458887e712ce1fbc4c887e9149e292c00d80b9120a33ac09c859b04ae03dc0e680588173006c210825700df147c5724067832e12e40504009800a000431487f116221fbc3b48bc30fd2293c52587f3052a007400d84d709ba136441b8905122a166c0d680450626176c2f3871502b607dc12b826d0f0e10a40d8806703761b22000c00300de035c00280b90012136c542880d10261c8c39786b109b601b4011804300f6029c1a0825704360fd417f8429000207640a182ea822f0fc404040d78d3e136c004406f80de37da004c00901ad044e4f38e0b0b31044615786cc821b006c26b882f005223d2085c40f09b21462084c0db0cf5041e03389cc820b24242bd81388203112c33d40f982fe07b41e7839715e503de28f85e513c503ce0b98b1681df13740b040e985b6089a072c909002a22ca070c06d004600f402785db15d61f343ea87c1162203bc63440b78ba602da02dce9700f600cc03680230bb6016a06ec4fd072e05fc23b8f3b032a3cb404d40d780de198a069c1b11ad2061a02ac0e901ce015205ac627160a1cf43f487ef0376070c3be87c1178608b40f040a9829223dc2108e40809705ac03b402380da167402580330152063c00d803900d2176c011804f067e2ddc05a848501e502d601e86650966034c0408047056a010416882d30292051450b82a6804701b401187cf163e176c2938b2b0101008e03685db00460202055c987010102a601c8069009600cc334809980de132a049c2c50cca01a203bc5a50b46032a039c4611a52022a02cc19703220a2202bca4f108a0202025c53b00da167c019403b922e167c48a40398b4201b2016c4b500b100a6237862f0fe22c445a384b308360b8400d8ceb0fce29fc3f78bc31ce22b6401d401d808620ac00d802d11d618a43f487ef0efa2f0c4c8801d007202ac2f284d90b6616d44f88a610352024c1f783510052238a01cc01d0c2e012c01688eb008618a43f986b10fde2f0c3f4877d1496015c3278577147620ac00d803901322c0c11685410c220cb420683c301520c241858ac305a20a5c471820f0d960a94153813d00e601dc4b084cf07c502a61e181910a2214340b084990ee2054204cc039003a00b447580430c521fcc35887ef13222f0c3f4877d00ae193c51d882b003616cc2da8099032e046409687410322065c30b8161062605dc30782cf0a22143414c40998096167400e80430c521fcc358805706120c2c16882970382238a01cc253119d00c620d846f027200e41708191006101f62f385e5062601f43aa800b116616d430180d6812b188c04a40938096010c31487ef1786015c1f280ab079e16740e0401d805a010c31487f116221f9c4b387ef13221da45e187e9147620ac00d878704da1084214801d0126026405480a50bca104c3dc88ce814b02941ab40a9808620ac022855f050d02963ae87610372075c09b409980361084473862300ae012c02186290fe22c443f9819109ba023c0ba88e511c602560bf84770145024e00d842111ce188c02b8429009600b447580430c521fc458887ef13221da45e187f3147620ac53085610bca024c472817f08ee025404c84dd02ea238c051c9a3079e026c2e481c08133010c01688eb0c521fbc4c88a610bca297c4158066812b29842f28a5f0322019a049c46f011e105c0c88197047200c603e823f15d1007600d802d1476010c47586290fd21e1c21088e70c461fc458887ef132220ac06d8031068a007452f408f88de106c09c848f0a350076140801c8063010c22f89c91036135447288bb033204e200ec6290fd21e1c214826d0fe61ac43f88b110fce259c525828303b205ac3a9801d138215142d9823f066a065c25c846f1b35007614181d90062007202bc02d11d623c4021801b096e2da2025c01b005a23b402188eb147620ac6ef8c210c5227c458187e90fde1f9c0d08a4b0f822f0c116896700960db44da83ad161607141d086ff0e2601f40b581f3023a0b5c2148263014a039405a4045883611bc3dc860b0c1e092c022834d007213740ad86b9011e015c0cc83cb06fd023e28d83c700b312e411c40458836183c125821d0f7211bc1be83750796372409c851b09ba136425c80948073106c28c8ceb00ad00b600d802d11ca010c237862f0fce29fc71888e70c461fbc5e1808f14ea377a016c02d0086233c02281d500b22c3a016c02d0086118431787f30d621fc458887e714fe1fbc512882b0036233c129847711ce107c7388a0d13960d4c24288bb033228d456380e11686085406e851914de0ac404984b70146083a016c043067e0264314801b0fd21fbc50c8bc3132203dc2068391068a0d745a688ed005a167460a82c8805b14bc3118043003601ac478802d00c639147b08039079e065405440f7919e0c0c3dc859d0bb2377c297803900d6018a04cc01b00860cfc46788e70186107c31787ef0fce1fc45e18a7f162239c41a28391081a1ee42898ddf013200b202dcb4d14f61ed458f8a4b0efa1f043e785430afa26d41d68cfb0c1a0e840a581a300b50176074815680b708ac02d404b80ba012a07ac48d0775) (ReplayFast.packedGroup 6 0x18b43328983042212cc3f78bc30fce29fc3f88b110056259c3b4801b005a188c0638045168e17642ed84d50d16080c168847b02122af2016c46f005a20dc48b85a3062a011200cc29500621674419890b0c5207a429380790fd21fbc20c87c117862644062801912e900c626585cd0cba1674237862d0fce29fc015802d0c462674018843b19de285c31840318a9a2eba016c0b3122d00ae718801a805314bc265837713060f443388a748033167450e857f027a08cc38980ca802f0264000400b8332005c016830a80130474800400180160014000801d0012052400c8747055e32a40404019800a000400e800b0012052402b8032802b06e40b580d12089002e0008005003a002400588fb04b23abc4b588d8801f0abc12c8a4f0e7209b43c38ab304de25a414d8429092e046c24a81a31686072c36d8f7a801b147c23780450bce0062005c009000a2d44000801d0036002c311800d0aee313431487e90fde1f9c3f88a4b149e1ce44c8896716221c346cc851f0f0e10a421380150036073400788f501920062007c01b005611dc0bf802900be026c2e480dd1e7619ec5fb800e8053188c4d14019883600a407b8018803f06c438b400d801200145a88001003a003431487e9149e2574527801b084e10a43f986b1003e0abc559826f0376072c36d8ab7032e15a200fc7e712ce1fbc4c88bc3149e36643e0877d1496006c21388fd039a2b342cf85db075a2eec607812e801b3a5c6d3400b801200145a88001003a006c061862b019e1fa43f787e70fe2292c527873913222c44006857700160abc559806f037606c438b803105a635aa005ca7f12ce006c47b810d09ae39c450683690a3e002a006c005000200740048b51001a006a00ac2af15661b340dd81b102d61c5c36a81f5092e12545a1811e801b030c31587e9149e25743f38a7f0efa00342108ae51826148c26b8a0d11fa2c040738c5b055e02ba006c0c30c561fcc35888f7122e064c683803a80170d4c006400980020024311800b08ee05fc051801480170004004862300a237dc4d1800b08f6043c00f8059083a0c7c27d803f0cf5016623d862300222ecc0ca894a8033016428d851909720062018c0c11326073200fc47b0c46268c67780ff130603ac1e786ca80170004005804f083600cc03d8005003a006c045803d033200c43d387af0f62270c58886b101ee005c00f8519096a13740a640318066147c0148fff00fe1674018879d03ca02040ea82531a0100c60cc841b00f6005c00f810b09660464018809301d2076c12587f680ff2cec04040518016013c0008033000a00740368051010100c600f851900330464077400b800200240058095002b00ac31180f9016d002e00280090002007400d86290fd21fbc525877d0f822f0c38680190016022c0188e97019a16ac237801501ca150c098805b8376078200cc001000a18a43f48a4b0e1a1fcc35887f116221fbc3b48bc30012007400d8909008a159c0188018803f12e46ca400b800a0024000801d0036016c01886290fd2292c386800b003d00c623d86231bee268c087807f1306133c10086cb02260f3c07580fe801718a43f48a4b0e1a1fcc35887f116221fbc4c887691786293c74b859b0052106c02280f70bce00c402c84dd0016146a02dc001000a18a43f48a4b0e1a1fcc35887f116221f9c4b387ef1322293c004843f003a006c02d88bf0b36147c06080b909ba1364042405b8c521fa4525870d003618a43f48a4f1496166c3f88b110fde264412b851f01ee03040148059011e2b9200fc90b002a02d200cc90908de106c41f857b020a007c08584dd096a002e25c814c80130004002801d00120da40058033008e016c2308087003237dc087808d0e5a070412b82d101550236002801d04ae147c08b405b801602f4000804700120da4002801d0036006412b805b08421e044e58df700f60bdc12082d1014a00f202dc0010012002c0238033017a001400e8a4b1ffe095c28f801b084201ec02d8c1d171a1e2454085e70bca1cd43ce8c7f01ae058425a84b90231016e002801d14963ffc28f807b00360d5402d803d090a045a02dc421048e2c0407184b509721e24065873503f90066019851f0036108403d802300da016c2ed835506a6095c6ab86f90dfa0dac3da87cd0f5a1f14116878f01620314292812e801700240008005003a030c0468019122a06b400540b981ae066405c851914c2181c0a7400b906e0da4005801a80a706ec4f7400b8c561fa45278a4b0b361fc458887e712ce1df412b81cd0f0e09b406b84b50972124c24a812b00a61d5c0dd800b13dd035e28a851302da106402c40b984ae066410a8519024e073c1f480de814b121408781c080fb18ac3f38a7f08920d4c3f986b10fe22c443f48a4b00fa03cc0c88a6a80330014000801d0036030c31587e714fe1d9c3f48a4b0e1a02943f38a7f139610844b387e920e6073463f80e7003208943c340a58002030c002862b0fd2006c21080a50a3e1e1a052c2570039023606180050012000400e801b09ae137426c8915106e0da400d81ad010b18ac3f789910fd2095c1368ae508520294083403b84ae245441b862b0fce259c3f78bc30fd2344448b803b15ca2c142968da1085206ec04240098002001400e801b011a002403d804f0066011c05e84210836)) (q (ReplayFast.packedGroup 5 0x18a43f48a4b1ffe1c343f78bc30f821df428f8ed708863ae4499822d16062eec02d40078c521fa4525870d0032006c0448577003a006c31487e9143213c428f8a4b0022001c3f389670fde264400b812b025a1c6c00a8617036206ec0ec8c0f05061b4c11e81f68033000431487e914961c343f389f30fde264482680030a3e156461580190bae153c3364019943209fc618830c802f16ec25f8b44802b16c423440118b7a195410f854280172b9c3f4400980c2032c3ac816b066a014a000c0010012002c19f806b004601b481380808017000400b800b0a5e2ebc0048001002e002c027801b008e0dec259837680170014004800b0046010c0a482af009e106c04083030fae1ac4654400b802e006c004806d0046013c0008005008601ec14a90150bb6038457580470f9e1f3423d87c103c641944c182110026095c0ec8233003e355a004c00100120cfc0358001002e00240088005003a002c02080bf16a2044447e8eb111a1002e0008005002e006c00e801100120cfc29d80c30c5a1fa43f787f10fe6293c5e1899116221ac44ae800b04b20abc559826f017e10e424290310a5a176c4ba85271c8203140bd84290029002e47e88f711a202a42ed80671442096c12e81bd009500260008009006e334a004c011000a005c00e801b0c521fa43f787f1149e2f0c3b48b1112ba0064004890b0a4e0b4c0074009855e096436686290fd21ce40048a4f12ba1fcc35887f116221fbc3b48bc3008a17942ed83130016320c36b811e803323d447e85db008900460008011067e01ac00c8001002e00441b48295000a007400d853b0c9e19942598983042200a4061862d0fde264401089170bb609e2010c62d0fe22c443f38a7f0fde2f0c26b80671ff6272c28984190042210c46d904b057a179c58540218c5a1fc458884d70a2610643f38a7f1ce20d4c4e58ffb00ce1fbc4c88527004a008441382928053188c07c40258c521fc458887e714fe1fbc51287e90efa094c23284d7141a019c0508a2b0a262d0c64c84190dda009200cc001002e0044265865d0282030c31687ef0fce1fc44c88a3914fe0cfc00d8d290876121405f80831dd20d8a008c001002e00a40028001002e006400e801b005620cc485862903d2149c3f787e70fe22f0c4c88a7f14722c4433280c5169a12cc267813b068a00b448286230062118404581f9002203d407e40318c462d341a28833003600c406b8071045211ec06a801080632d341a2883309aa137422b845f08f6036c45f81991592040c28d8419039e39d4026402d88ca135c03389cb037a3fec289802108320a4a015c001000a005c00e801908de) (q (ReplayFast.packedGroup 4 0x6c3f4826d0f82005c003800f05820b0c1c08029002a002c6078429028605ac03b801e801f0064001801d04ae18a43f38967039a1fbc4c88017000e1b340af80bf0082003c01280290046002c60780ad046900960018381000d008601b85528033000c00e82c51c8e006a005c7ef1322000c00e8029004600842ae800a8007000c012801100f6010c04f80190bc6029c08a866d1a7602fc07d84b3007a35042f18011013e010c02380bd070a2b4c5aa804f1016204440984b30062286458886b100e600f40178956804b000c013802500e9009e001802701b201d2018c4b310e100b60ea87e90fce05bc3c389670bca017414340278c521fa451f8a4f058a009c01a402b800e010c019801110a60202000c001017500a60008442804b00042a7402380023caa010c00101e1007e00080488033000404e40178002212a00ac001126500460008068801f0004487400d8002246a004c00111bd001e0008007125a002400d86290fd2286425b809680130004003892d1dda0004496892f033a3912003c0010032007400d851f0c521fa43f787e70fe2292c50c8bc30ed2264453f8b110e1a001c7ff801100c60034487800f036e030c0338e710842135c1a9878700fa097467d8008801f000400d862308ee04040ca846d12023dbc00740118002) (ReplayFast.packedGroup 3 0x28003003a001c12b807b0022006c000804708420024019800b0ffe2004391872f0dfa2f0c03281cd18fe1474294852b001a013c00781e702b60154381820d0446071c2ad8aee801f00cc2ce8020801b147463f8257039a01ec008833f0aae16740408825041a17940ad400b800e000c00d8011150e0072004c51f1b0e2562000c003003a001c12b8011013e01ec00d802b00120a541c0803900da00044ab85270bb61ffc37e8bff163e004c2148251181e08cc06987168013001c0488010800f000c00e801b0032005c3148257000e0034210802d0011001e00c8003003a18a43f7899104ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h28 h32 h48 h51 h52 h56 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1039,(R u71 Z1999 71),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u71 Z302 71),Z3975,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u27 Z1339 27),Z2259,Z3257⟩,⟨⟨(R Z550 u28 28),Z4088,(R Z550 u28 28),(R Z550 u28 28)⟩,(R u32 Z1595 32),(R Z2432 u112 112),Z3489⟩,⟨(R u71 Z726 71),Z1828,(R Z2725 u61 61),Z3718⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1076 6),(R u57 Z2076 57),(R u121 Z3028 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3997,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1468,Z2304,Z3323⟩,⟨⟨(R Z601 u5 5),Z4135,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u65 Z1673 65),(R u57 Z2493 57),Z3564⟩,⟨(R u1 Z795 1),Z1869,(R u56 Z2755 56),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3926,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1150 71),Z2174,Z3097⟩,⟨⟨Z424,Z4022,Z424,Z424⟩,(R u32 Z1492 32),(R u48 Z2345 48),Z3373⟩,⟨(R u6 Z638 6),(R u106 Z1736 106),(R (R Z2562 u52 52) u58 58),Z3603⟩,⟨Z860,(R u6 Z1915 6),Z2784,Z3803⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3947,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u27 Z1231 27) 57),Z2223,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z481,(R Z4047 u84 84),Z481,Z481⟩,(R u32 Z1543 32),(R u48 Z2388 48),Z3432⟩,⟨(R u7 Z688 7),(R Z1795 u115 115),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3651⟩,⟨Z954,(R u70 Z1951 70),(R u56 Z2810 56),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,(R u71 Z2004 71),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z310 71),Z3979,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2269,(R Z3261 u125 125)⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u48 Z2439 48),Z3509⟩,⟨(R u71 Z732 71),Z1839,Z2733,Z3724⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3906 u84 84),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R u57 Z2083 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4005,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1478 u94 94) u125 125),(R (R Z2323 u105 105) u125 125),Z3331⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,(R u65 Z1685 65),(R u57 (R u51 Z2502 51) 57),Z3570⟩,⟨(R u1 Z806 1),Z1883,Z2759,Z3776⟩⟩,⟨⟨⟨Z162,Z3934,Z162,Z162⟩,(R u32 Z1168 32),(R Z2191 u59 59),(R Z3101 u122 122)⟩,⟨⟨(R Z446 u42 42),Z4029,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u32 Z1497 32),(R u106 Z2362 106),Z3380⟩,⟨(R u6 Z648 6),(R u51 Z1749 51),Z2568,Z3616⟩,⟨Z870,(R u6 Z1923 6),Z2788,Z3823⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3955,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1274,Z2231,Z3211⟩,⟨⟨(R u27 Z493 27),Z4054,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1552 27),Z2393,Z3437⟩,⟨(R u7 Z697 7),Z1799,(R (R u51 Z2620 51) u59 59),Z3656⟩,⟨(R (R Z976 u28 28) u52 52),(R u7 Z1965 7),(R u56 Z2814 56),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1057,(R u56 Z2017 56),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3983,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2278,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,(R u1 Z1647 1),(R u48 Z2450 48),Z3515⟩,⟨(R u48 (R u32 Z749 32) 48),Z1847,Z2745,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3912,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1120 7),(R u106 Z2158 106),Z3083⟩,⟨⟨(R u1 Z382 1),Z4011,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1483 32),(R (R Z2328 u105 105) u125 125),Z3339⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,Z1699,(R u121 Z2522 121),Z3577⟩,⟨Z814,Z1890,(R u56 Z2764 56),Z3783⟩⟩,⟨⟨⟨Z189,Z3938,Z189,Z189⟩,(R u56 (R u32 Z1178 32) 56),(R Z2196 u59 59),Z3178⟩,⟨⟨(R u106 Z457 106),(R Z4034 u84 84),(R u106 Z457 106),(R u106 Z457 106)⟩,Z1534,(R u106 Z2374 106),Z3390⟩,⟨(R u70 Z661 70),(R u51 Z1758 51),(R Z2588 u122 122),Z3620⟩,⟨(R u27 Z903 27),(R u70 Z1938 70),(R Z2801 u120 120),Z3829⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3961,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1293 u28 28) u58 58),(R u48 Z2241 48),Z3242⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,(R (R Z1581 u91 91) u96 96),Z2419,Z3445⟩,⟨(R u7 Z704 7),Z1808,(R (R (R Z2696 u84 84) u115 115) u120 120),Z3663⟩,⟨Z1022,(R u7 Z1974 7),(R u51 Z2819 51),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3897,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1069 6),(R u56 (R u48 Z2025 48) 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3991,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1434,(R Z2297 u61 61),Z3319⟩,⟨⟨Z580,Z4129,Z580,Z580⟩,(R u1 Z1655 1),(R (R u48 Z2460 48) u64 64),Z3522⟩,⟨(R u48 (R u32 Z758 32) 48),Z1851,(R Z2751 u125 125),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3087⟩,⟨⟨(R u65 Z399 65),(R Z4015 u84 84),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1487,(R u48 Z2333 48),Z3353⟩,⟨⟨(R Z628 u69 69),Z4166,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u106 Z1724 106),(R Z2537 u115 115),Z3591⟩,⟨Z849,(R Z1901 u69 69),(R u56 Z2768 56),Z3789⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3943,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1223 57),(R Z2218 u105 105),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z468,(R Z4041 u84 84),Z468,Z468⟩,(R u32 Z1538 32),(R u48 Z2384 48),Z3415⟩,⟨(R u70 Z674 70),Z1773,(R (R Z2593 u82 82) u122 122),Z3641⟩,⟨(R u51 (R u27 Z913 27) 51),(R u70 Z1946 70),Z2806,Z3833⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3969,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u106 Z2252 106),Z3247⟩,⟨⟨Z527,Z4081,Z527,Z527⟩,(R (R Z1585 u91 91) u96 96),Z2424,Z3479⟩,⟨(R u71 Z717 71),(R Z1822 u52 52),Z2707,Z3697⟩,⟨Z1032,(R u71 Z1988 71),Z2847,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1041,(R u71 Z2000 71),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z303 71),Z3976,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u106 Z2263 106),(R Z3258 u125 125)⟩,⟨⟨(R Z552 u28 28),Z4089,(R Z552 u28 28),(R Z552 u28 28)⟩,(R u32 Z1601 32),(R Z2433 u112 112),Z3491⟩,⟨(R u71 Z727 71),Z1833,Z2729,Z3719⟩⟩,⟨⟨⟨Z35,Z3903,Z35,Z35⟩,(R u6 Z1077 6),(R u57 Z2078 57),(R u121 Z3037 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3998,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1475 u89 89) u94 94),Z2306,Z3325⟩,⟨⟨(R Z602 u5 5),Z4137,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u65 Z1676 65),(R u57 Z2496 57),Z3566⟩,⟨(R u1 Z798 1),(R Z1874 u5 5),(R u56 Z2756 56),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1152 71),Z2181,Z3098⟩,⟨⟨Z427,Z4023,Z427,Z427⟩,(R u32 Z1493 32),(R Z2354 u42 42),Z3375⟩,⟨(R u6 Z642 6),Z1742,(R (R Z2563 u52 52) u58 58),Z3613⟩,⟨Z863,(R u6 Z1918 6),Z2785,Z3805⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3948,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 (R u27 Z1232 27) 57),(R u48 Z2228 48),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u27 Z484 27),Z4049,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1545 27),(R u48 Z2389 48),Z3433⟩,⟨(R u7 Z691 7),(R Z1796 u115 115),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3652⟩,⟨(R (R Z973 u28 28) u52 52),Z1952,(R u56 (R u51 Z2811 51) 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1051 u69 69),Z2005,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3980,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u27 Z1348 27) u59 59),(R Z2274 u112 112),(R Z3263 u125 125)⟩,⟨⟨Z567,Z4108,Z567,Z567⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 Z2440 48),Z3510⟩,⟨Z739,Z1841,Z2736,Z3733⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3907,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),(R Z2086 u42 42),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z376 1),Z4006,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,(R Z1687 u105 105),(R u57 (R u51 Z2503 51) 57),Z3572⟩,⟨(R u1 Z808 1),Z1884,Z2760,Z3778⟩⟩,⟨⟨⟨Z163,Z3935,Z163,Z163⟩,(R u56 (R u32 Z1172 32) 56),(R Z2193 u59 59),(R Z3102 u122 122)⟩,⟨⟨Z448,Z4030,Z448,Z448⟩,Z1499,Z2363,Z3382⟩,⟨(R u6 Z650 6),Z1751,Z2570,Z3617⟩,⟨Z898,(R u6 Z1924 6),Z2796,Z3826⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3956,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1286,Z2232,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,(R u27 Z1553 27),Z2394,Z3439⟩,⟨(R u7 Z700 7),Z1800,Z2687,Z3658⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1967 7),(R u56 Z2815 56),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1060 6),(R u56 (R u48 Z2019 48) 56),(R u57 Z2926 57)⟩,⟨⟨Z315,Z3984,Z315,Z315⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2281,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z577,Z4123,Z577,Z577⟩,(R u1 Z1649 1),(R (R u48 Z2456 48) u64 64),Z3517⟩,⟨(R u32 Z751 32),Z1848,(R Z2747 u125 125),Z3746⟩⟩,⟨⟨⟨Z88,Z3915,Z88,Z88⟩,(R u7 Z1122 7),(R u106 Z2161 106),Z3084⟩,⟨⟨(R u1 Z383 1),Z4012,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1484 32),Z2329,Z3341⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,Z1705,(R u121 Z2523 121),Z3578⟩,⟨(R u65 Z837 65),Z1892,(R u56 Z2765 56),Z3784⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3940,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u56 (R u32 Z1181 32) 56),Z2214,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u106 Z460 106),(R Z4036 u84 84),(R u106 Z460 106),(R u106 Z460 106)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2379 u112 112),Z3403⟩,⟨(R u70 Z664 70),(R u51 Z1760 51),(R (R Z2589 u82 82) u122 122),Z3632⟩,⟨(R u51 Z905 51),(R u70 Z1940 70),(R Z2802 u120 120),Z3830⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3962,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1295 u28 28) u58 58),(R u48 Z2242 48),Z3243⟩,⟨⟨(R Z521 u91 91),Z4062,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1582 u91 91) u96 96),Z2420,Z3446⟩,⟨(R u7 Z706 7),Z1810,(R (R Z2697 u84 84) u115 115),Z3665⟩,⟨(R Z1025 u5 5),(R u7 Z1976 7),(R u51 Z2823 51),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),(R u56 (R u48 Z2028 48) 56),(R u121 Z2936 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3992,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1450 u61 61),(R Z2299 u61 61),Z3320⟩,⟨⟨Z590,Z4130,Z590,Z590⟩,(R u1 Z1656 1),(R (R u48 Z2461 48) u64 64),Z3524⟩,⟨(R (R Z789 u96 96) u112 112),Z1852,(R Z2752 u125 125),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1129 7),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3088⟩,⟨⟨(R u65 Z405 65),Z4016,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1488,Z2337,Z3355⟩,⟨⟨(R Z631 u69 69),Z4167,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u106 Z1727 106),Z2541,Z3593⟩,⟨Z854,(R Z1902 u69 69),Z2770,Z3791⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3944,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u57 Z1225 57),(R Z2219 u105 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z474,(R Z4043 u84 84),Z474,Z474⟩,(R u32 (R u27 Z1539 27) 32),(R u48 Z2385 48),Z3417⟩,⟨(R u70 Z677 70),Z1774,(R u51 Z2607 51),Z3642⟩,⟨(R u51 (R u27 Z916 27) 51),(R u70 Z1947 70),(R u56 (R u51 Z2807 51) 56),Z3835⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3970,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R u106 Z2253 106),Z3254⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,(R Z1586 u91 91),Z2425,Z3483⟩,⟨(R u71 Z720 71),(R Z1823 u52 52),Z2713,Z3701⟩,⟨Z1034,(R u71 Z1991 71),(R (R Z2853 u115 115) u120 120),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1043,(R u71 Z2002 71),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z308 71),Z3977,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u106 Z2264 106),(R Z3259 u125 125)⟩,⟨⟨(R Z553 u28 28),Z4103,(R Z553 u28 28),(R Z553 u28 28)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2436 48),Z3495⟩,⟨(R u71 Z729 71),Z1835,Z2730,Z3721⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3904,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R u57 Z2080 57),Z3052⟩,⟨⟨Z368,Z4001,Z368,Z368⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2311,Z3327⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,(R u65 Z1679 65),(R u57 Z2497 57),Z3568⟩,⟨(R u1 Z802 1),(R Z1875 u5 5),(R u56 Z2757 56),Z3764⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,(R u71 Z1153 71),Z2185,(R Z3099 u122 122)⟩,⟨⟨Z433,Z4025,Z433,Z433⟩,(R u32 Z1494 32),(R u106 Z2360 106),Z3376⟩,⟨(R u6 Z644 6),Z1746,(R (R Z2565 u52 52) u58 58),Z3614⟩,⟨Z866,(R u6 Z1920 6),Z2786,Z3806⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3951,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1234 57),(R u48 Z2229 48),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u27 Z486 27),Z4051,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u27 Z1547 27),(R u48 Z2390 48),Z3434⟩,⟨(R u7 Z694 7),(R Z1797 u115 115),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3653⟩,⟨(R Z974 u52 52),Z1958,(R u56 (R u51 Z2812 51) 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1053 u69 69),Z2011,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z312 71),(R Z3981 u84 84),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1417,Z2276,Z3291⟩,⟨⟨Z569,Z4110,Z569,Z569⟩,Z1640,(R u48 Z2444 48),Z3512⟩,⟨(R u32 Z745 32),Z1842,Z2738,Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),(R u106 Z2154 106),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z377 1),Z4009,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1480 u89 89) u125 125),(R Z2326 u125 125),Z3335⟩,⟨⟨Z616,Z4151,Z616,Z616⟩,Z1693,(R u57 Z2505 57),Z3574⟩,⟨(R u1 Z809 1),Z1886,Z2761,Z3780⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,(R u32 Z1174 32),(R Z2194 u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u106 Z451 106),Z4031,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1500,Z2365,Z3384⟩,⟨(R u6 Z651 6),(R u51 Z1752 51),Z2573,Z3618⟩,⟨(R u27 Z900 27),(R u6 Z1925 6),Z2797,Z3827⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3959,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1291 u28 28) u58 58),Z2233,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z504,Z4058,Z504,Z504⟩,Z1575,Z2395,Z3441⟩,⟨(R u7 Z701 7),Z1801,(R (R Z2694 u115 115) u120 120),Z3660⟩,⟨Z1004,(R u7 Z1968 7),(R u51 Z2817 51),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1063 6),(R u48 Z2022 48),(R u57 Z2927 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1428,Z2283,Z3317⟩,⟨⟨Z578,Z4125,Z578,Z578⟩,(R u1 Z1650 1),(R (R u48 Z2458 48) u64 64),Z3519⟩,⟨(R u48 Z752 48),Z1849,(R Z2748 u125 125),Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3916,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1124 7),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3085⟩,⟨⟨Z391,Z4013,Z391,Z391⟩,(R u32 Z1485 32),(R u48 Z2331 48),Z3351⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R Z1715 u42 42),(R u121 Z2531 121),Z3579⟩,⟨(R (R Z840 u82 82) u89 89),Z1895,(R u56 Z2766 56),Z3786⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3941,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),Z2215,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u106 Z463 106),(R Z4038 u84 84),(R u106 Z463 106),(R u106 Z463 106)⟩,(R u32 Z1536 32),Z2382,Z3412⟩,⟨(R u70 Z668 70),(R u51 Z1763 51),(R (R Z2591 u82 82) u122 122),Z3633⟩,⟨(R u51 (R u27 Z907 27) 51),(R u70 Z1941 70),(R Z2803 u120 120),Z3831⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3965,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R Z1316 u82 82) u89 89) u94 94),Z2243,Z3244⟩,⟨⟨(R Z525 u91 91),Z4078,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1583 u91 91) u96 96),Z2421,Z3463⟩,⟨Z709,(R Z1820 u52 52),(R (R (R Z2698 u84 84) u115 115) u120 120),Z3670⟩,⟨(R Z1027 u5 5),(R u7 Z1978 7),(R u51 Z2824 51),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),(R (R Z2061 u112 112) u120 120),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3995,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1451 u61 61),(R Z2300 u61 61),Z3321⟩,⟨⟨Z596,Z4131,Z596,Z596⟩,(R u1 Z1659 1),Z2488,Z3525⟩,⟨(R (R Z790 u96 96) u112 112),Z1860,Z2753,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1130 7),(R (R u106 Z2169 106) u122 122),Z3095⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4018,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1490,Z2339,Z3359⟩,⟨Z633,(R u106 Z1730 106),Z2548,Z3596⟩,⟨Z856,(R u6 Z1912 6),Z2771,Z3792⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3945 u84 84),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1226 57),(R Z2220 u105 105),Z3198⟩,⟨⟨Z478,(R Z4045 u84 84),Z478,Z478⟩,(R u32 (R u27 Z1540 27) 32),(R u48 Z2386 48),Z3420⟩,⟨(R Z682 u94 94),Z1777,(R u51 Z2610 51),Z3644⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),(R u70 Z1949 70),(R u56 Z2808 56),Z3837⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3973,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2257,Z3255⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R u32 Z1589 32),Z2427,Z3486⟩,⟨(R u71 Z721 71),(R Z1824 u52 52),(R Z2721 u61 61),Z3706⟩,⟨Z1035,(R u71 Z1993 71),(R (R Z2854 u115 115) u120 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1045,(R u71 Z2003 71),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z309 71),Z3978,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u106 Z2265 106),(R Z3260 u125 125)⟩,⟨⟨Z555,Z4104,Z555,Z555⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2437 48),Z3508⟩,⟨(R u71 Z730 71),Z1837,Z2732,Z3722⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3905 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1105 u82 82) u94 94),(R u57 Z2081 57),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4002,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2317,Z3328⟩,⟨⟨Z610,Z4139,Z610,Z610⟩,(R u65 Z1682 65),(R u57 (R u51 Z2499 51) 57),Z3569⟩,⟨(R u1 Z804 1),Z1881,Z2758,Z3775⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,(R u71 Z1156 71),Z2188,(R Z3100 u122 122)⟩,⟨⟨(R Z443 u42 42),Z4027,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u32 Z1496 32),(R u106 Z2361 106),Z3378⟩,⟨(R u6 Z647 6),Z1748,(R (R Z2567 u52 52) u58 58),Z3615⟩,⟨Z868,(R u6 Z1921 6),Z2787,Z3816⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3952,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1269,(R u48 Z2230 48),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u27 Z490 27),Z4053,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1549,(R u48 Z2392 48),Z3436⟩,⟨(R u7 Z695 7),(R Z1798 u115 115),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3654⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1962 7),(R u56 (R u51 Z2813 51) 56),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1054 u69 69),(R u48 Z2016 48),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z313 71),(R Z3982 u84 84),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2277,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z574,Z4111,Z574,Z574⟩,(R u1 Z1644 1),(R u48 Z2448 48),Z3514⟩,⟨(R u48 Z746 48),Z1846,Z2739,Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3911,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),(R u106 Z2156 106),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4010,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1482 32),(R (R Z2327 u105 105) u125 125),Z3337⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,Z1696,(R u121 Z2519 121),Z3575⟩,⟨(R u1 Z811 1),Z1889,Z2762,Z3782⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3937,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u56 Z1176 56),(R Z2195 u59 59),Z3158⟩,⟨⟨(R u106 Z454 106),(R Z4032 u84 84),(R u106 Z454 106),(R u106 Z454 106)⟩,Z1506,(R u106 Z2372 106),Z3385⟩,⟨(R u6 Z653 6),(R u51 Z1754 51),Z2579,Z3619⟩,⟨(R u51 Z902 51),(R u70 Z1935 70),(R Z2800 u120 120),Z3828⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3960,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1292 u28 28) u58 58),(R u48 Z2240 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z507,Z4060,Z507,Z507⟩,Z1576,Z2399,Z3443⟩,⟨(R u7 Z703 7),Z1803,(R (R (R Z2695 u84 84) u115 115) u120 120),Z3661⟩,⟨Z1019,(R u7 Z1971 7),(R u51 Z2818 51),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1067 6),(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3988,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1429,Z2289,Z3318⟩,⟨⟨Z579,Z4127,Z579,Z579⟩,(R u1 Z1653 1),(R (R u48 Z2459 48) u64 64),Z3521⟩,⟨(R u48 (R u32 Z755 32) 48),Z1850,(R Z2750 u125 125),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1126 7),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3086⟩,⟨⟨(R u65 Z396 65),Z4014,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1486,(R u48 Z2332 48),Z3352⟩,⟨⟨(R Z627 u69 69),Z4165,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u106 Z1721 106),(R u121 Z2532 121),Z3589⟩,⟨Z847,(R Z1900 u69 69),(R u56 Z2767 56),Z3787⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3942,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2217 u105 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u106 Z466 106),(R Z4039 u84 84),(R u106 Z466 106),(R u106 Z466 106)⟩,(R u32 Z1537 32),(R u48 Z2383 48),Z3413⟩,⟨(R u70 Z670 70),Z1768,(R (R Z2592 u82 82) u122 122),Z3635⟩,⟨(R u51 Z911 51),(R u70 Z1944 70),(R Z2805 u120 120),Z3832⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3966,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R u106 Z2251 106),Z3245⟩,⟨⟨(R Z526 u91 91),Z4080,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1584 u96 96),Z2422,Z3467⟩,⟨(R u71 Z714 71),Z1821,Z2700,Z3686⟩,⟨(R Z1028 u5 5),Z1979,Z2846,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),(R (R Z2063 u112 112) u120 120),(R u121 Z3026 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3996,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1453 u61 61),(R Z2302 u61 61),Z3322⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R u65 Z1670 65),(R u57 (R u51 Z2490 51) 57),Z3563⟩,⟨Z792,Z1866,(R u56 Z2754 56),Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3925,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),Z2170,Z3096⟩,⟨⟨Z421,Z4020,Z421,Z421⟩,Z1491,(R u48 Z2343 48),Z3372⟩,⟨(R u6 Z635 6),(R u106 Z1733 106),Z2560,Z3602⟩,⟨Z858,(R u6 Z1914 6),Z2778,Z3801⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3946 u84 84),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2222 u105 105),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u27 Z480 27),(R Z4046 u84 84),(R u27 Z480 27),(R u27 Z480 27)⟩,(R u32 (R u27 Z1541 27) 32),(R u48 Z2387 48),Z3427⟩,⟨Z686,Z1783,(R u51 Z2613 51),Z3645⟩,⟨Z952,(R u70 Z1950 70),(R u56 Z2809 56),Z3839⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3974,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u27 Z1333 27),Z2258,Z3256⟩,⟨⟨Z534,Z4087,Z534,Z534⟩,(R u32 Z1590 32),(R Z2430 u112 112),Z3488⟩,⟨(R u71 Z723 71),(R Z1825 u52 52),(R Z2722 u61 61),Z3716⟩,⟨Z1037,(R u71 Z1997 71),(R (R Z2855 u115 115) u120 120),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
