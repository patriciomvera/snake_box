import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (lf 3288703013) (lf 16040845519) (lf 131407411994831)) (node (node (lf 1695903) (lf 10200743953) (lf 1695903) (lf 1695903)) (lf 12416614552) (lf 136903761928345) (lf 210015244632158)) (node (node (lf 6789122479188201341064) (lf 125357748158536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 5570617411) (lf 1585318752055656528) (lf 3178789)) (node (lf 270361) (lf 128107668971721) (lf 136904835915977) (lf 3195219))) (node (node (node (lf 73733) (lf 1089576) (lf 73733) (lf 73733)) (lf 7449468971) (lf 14832836805) (lf 15638077617)) (node (node (lf 5570207763) (lf 15435874321) (lf 5570207763) (lf 5570207763)) (lf 4094124085) (lf 999920078253801626) (lf 1153061708313116862)) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (lf 13490495683) (lf 15772459235) (lf 3178801)) (node (lf 55528894308389) (lf 120410282221763) (lf 130307900334283) (lf 3490145))) (node (node (node (lf 1122313) (lf 15704563818) (lf 1122313) (lf 1122313)) (lf 3288719401) (lf 12617996333166656897046) (lf 17114783975)) (node (node (lf 10182836931263069331460) (lf 128653061865496) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 4228341807) (lf 8523604059) (lf 3547567)) (node (lf 10537361557) (lf 118210990497987) (lf 128108474425541) (lf 3522871)) (node (lf 126455515504774) (lf 14027432139) (lf 7315742765) (lf 3441003))) (node (node (node (lf 1679533) (lf 13422362631) (lf 1679533) (lf 1679533)) (lf 29140480991253) (lf 66526426882121) (lf 141303956185273)) (node (node (lf 84023517438318590189256710) (lf 119858847760436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200551866527) (lf 140202699612319) (lf 3178773)) (node (lf 6375858207) (lf 40136939708425) (lf 131407277777123) (lf 3342661)) (node (lf 129204361732267) (lf 5302214727) (lf 69826438324303) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 5436448841) (lf 140203773452495)) (node (node (lf 139273) (lf 12080021521) (lf 139273) (lf 139273)) (lf 33539064487963) (lf 50033349713947) (lf 141304358953183)) (node (node (lf 7969822190145161576584) (lf 139651399532616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 13624713411) (lf 1585317652275527712) (lf 3162407)) (node (lf 2617548835) (lf 8560262138234951729288) (lf 16712016073) (lf 3408215))) (node (node (node (lf 1122437) (lf 12483338298) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 14765719748) (lf 1153052362329948336)) (node (node (lf 3422773267) (lf 16643981329) (lf 3422773267) (lf 3422773267)) (lf 4094124085) (lf 6241869901) (lf 3162371)) (node (node (lf 120409073901723) (lf 128658296356966) (lf 120409073901723) (lf 120409073901723)) (lf 15369576645) (lf 15504007363) (lf 3309873)) (node (lf 1368103) (lf 129206509461699) (lf 131407411962027) (lf 3424613))) (node (node (node (lf 900799099506311300) (lf 17046741118) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318457409680) (lf 122610110881991) (lf 2039929)) (node (node (lf 12147925139) (lf 12482723880) (lf 12147925139) (lf 12147925139)) (lf 516127) (lf 6376054815) (lf 3178765)) (node (lf 14832345237) (lf 127008023060679) (lf 129757943210210) (lf 3522875)) (node (lf 26940786647049) (lf 14027432133) (lf 15906726117) (lf 3342701))) (node (node (node (lf 647185) (lf 14630469639) (lf 647185) (lf 647185)) (lf 1387141674136010772) (lf 5973286937) (lf 1153058410315186360)) (node (node (lf 118208171532435) (lf 136351522422836) (lf 118208171532435) (lf 118208171532435)) (lf 1144019321196232862) (lf 1004422578034032798) (lf 3227927)) (node (lf 14966595743) (lf 99135164195684672269221896) (lf 128108608413863) (lf 3424585)) (node (lf 102816082649251) (lf 7449731143) (lf 13503584176538450182190) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 1105925) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 14027432137) (lf 17248936173)) (node (node (lf 1187977) (lf 13422362641) (lf 1187977) (lf 1187977)) (lf 11584825526706189451290) (lf 12765561280206010400794) (lf 141304358756543)) (node (node (lf 50031738740763) (lf 128657222615126) (lf 50031738740763) (lf 50031738740763)) (lf 15235375299) (lf 6778806339) (lf 3424553)) (node (lf 15235080355) (lf 50032947060803) (lf 59930565173323) (lf 3539287))) (node (node (node (lf 73735) (lf 14362386518) (lf 73735) (lf 73735)) (lf 11745452199) (lf 14765555860) (lf 811059)) (node (node (lf 10403094675) (lf 10200875032) (lf 10403094675) (lf 10403094675)) (lf 4094074909) (lf 761933) (lf 3227907)) (node (node (lf 2214830107) (lf 139653681234026) (lf 2214830107) (lf 2214830107)) (lf 47833655337027) (lf 8634112179769926238370) (lf 3473717)) (node (lf 56628003282983) (lf 1053955576194228418) (lf 1071986469458690218) (lf 3359079))) (node (node (node (lf 368669) (lf 10200743943) (lf 368669) (lf 368669)) (lf 3557187603) (lf 999917878962077846) (lf 25233924184)) (node (node (lf 6641530511650192507012) (lf 15301640232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228341807) (lf 52232909938719) (lf 3293453)) (node (lf 2214846487) (lf 7896134315035445444742) (lf 1892455) (lf 3440961)) (node (lf 1333091880732491784) (lf 15906480325) (lf 130307900350637) (lf 3342703))) (node (node (node (lf 9961593105864873607174) (lf 15435874311) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482900) (lf 16711885015) (lf 25502253148)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 4228259873) (lf 6376104025) (lf 3424537)) (node (lf 12819095703) (lf 12101460473106039078920) (lf 9076843046387410583718) (lf 3162443)) (node (lf 837765199746654370) (lf 14027448519) (lf 16040943823) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 1187973) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 5839151123) (lf 17248919761)) (node (node (lf 1204243) (lf 14630469649) (lf 1204243) (lf 1204243)) (lf 12752216218) (lf 122610245001371) (lf 140203773386943)) (node (node (lf 87421711769747) (lf 126458467762266) (lf 87421711769747) (lf 87421711769747)) (lf 55530505150531) (lf 6913024035) (lf 3162411)) (node (lf 55528088969251) (lf 12175256455500821782594) (lf 13355938164705535475754) (lf 3318163))) (node (node (node (lf 1122439) (lf 15301910628) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 47834326425623) (lf 2015458)) (node (node (lf 29138736029715) (lf 117657945423896) (lf 29138736029715) (lf 29138736029715)) (lf 4094074925) (lf 121510666272924) (lf 3416479)) (node (lf 4093878293) (lf 56630687899719) (lf 1603340847750594596) (lf 3408183)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 1941613) (lf 3506535))) (node (node (node (lf 1679505) (lf 12080021511) (lf 1679505) (lf 1679505)) (lf 3959840803) (lf 1777753) (lf 136905775456473)) (node (node (lf 47830836387863) (lf 17046683688) (lf 47830836387863) (lf 47830836387863)) (lf 69823216705567) (lf 122610245099727) (lf 3244303)) (node (lf 4228112411) (lf 8486466157489704943750) (lf 1612349146651181094) (lf 3359043)) (node (lf 58827831861283) (lf 5436465227) (lf 1957999) (lf 3424627))) (node (node (node (lf 1302663) (lf 16643981319) (lf 1302663) (lf 1302663)) (lf 170427658059798) (lf 136903762043033) (lf 208914457788476)) (node (node (lf 10330573011789929414664) (lf 136351925076026) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 175925887369248) (lf 6376071201) (lf 3162395)) (node (lf 2214846489) (lf 119311039013061) (lf 136904835916005) (lf 3178833)) (node (lf 1053944579064422562) (lf 14966972619) (lf 16040911023) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (lf 4094042157) (lf 8781650092566125297862) (lf 131407411994799)) (node (node (lf 1695919) (lf 10201735192) (lf 1695919) (lf 1695919)) (lf 16644513972) (lf 1117012018962432152) (lf 210015244632126)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 6644359235) (lf 1585318752055656480) (lf 3195173)) (node (lf 88521290514576) (lf 8560262142083443769540) (lf 16712016101) (lf 3227987))) (node (node (node (lf 172037) (lf 12080021509) (lf 172037) (lf 172037)) (lf 4228243495) (lf 14832836757) (lf 1153052362330144976)) (node (node (lf 1812127763) (lf 15436226662) (lf 1812127763) (lf 1812127763)) (lf 499771) (lf 120960977551514) (lf 1148553160883421374)) (node (node (lf 120409073885339) (lf 128658162139236) (lf 120409073885339) (lf 120409073885339)) (lf 13758931139) (lf 15369789635) (lf 3211569)) (node (lf 55528894341157) (lf 129206375243971) (lf 130307900334251) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 16643981317) (lf 40134926082057) (lf 40134926082057)) (lf 3288703017) (lf 12617969311018801217558) (lf 17114783959)) (node (node (lf 10268876947) (lf 136349643374616) (lf 10268876947) (lf 10268876947)) (lf 4228341791) (lf 6376087583) (lf 3383707)) (node (lf 14832345243) (lf 127007083520195) (lf 130307497681093) (lf 3359035)) (node (lf 26940786663461) (lf 13758980293) (lf 7315693645) (lf 3457387))) (node (node (node (lf 918828892453732484) (lf 13422878792) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387141674136125476) (lf 48934106505241) (lf 141303956054201)) (node (node (lf 87421443301523) (lf 125356405981236) (lf 87421443301523) (lf 87421443301523)) (lf 105015844126878) (lf 140202699579599) (lf 3195157)) (node (lf 10805829787) (lf 44535120453641) (lf 128108608643271) (lf 3342663)) (node (lf 102815948431523) (lf 6375989323) (lf 69826438324271) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 12396576851988690042896) (lf 140203773452463)) (node (node (lf 270353) (lf 12080783412) (lf 270353) (lf 270353)) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 141304358953151)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 15235326147) (lf 1859683) (lf 3227943)) (node (lf 2885984291) (lf 8560262142083443769480) (lf 1117020816129425608) (lf 3424599))) (node (node (node (lf 1220741) (lf 13422362629) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 120960776175764) (lf 1153052362061512880)) (node (node (lf 5570256915) (lf 16644186232) (lf 5570256915) (lf 5570256915)) (lf 4094124077) (lf 761947) (lf 3187075)) (node (node (lf 120409073868947) (lf 136354877866086) (lf 120409073868947) (lf 120409073868947)) (lf 15369609413) (lf 15504007331) (lf 3375413)) (node (lf 2751782947) (lf 129207314800843) (lf 131407411765419) (lf 3457381))) (node (node (node (lf 237585) (lf 1187847) (lf 237585) (lf 237585)) (lf 434227) (lf 135804653084887) (lf 25233924184)) (node (node (lf 10537345173) (lf 13422362664) (lf 10537345173) (lf 10537345173)) (lf 1040447) (lf 8523604047) (lf 3195149)) (node (lf 990879889489084564) (lf 127007486173379) (lf 127558718603460) (lf 3350935)) (node (lf 1333091880732508196) (lf 14832771277) (lf 15906726093) (lf 3162479))) (node (node (node (lf 385055) (lf 14630838362) (lf 385055) (lf 385055)) (lf 1507509) (lf 8120901657) (lf 1153058410315055288)) (node (node (lf 711652314142883974) (lf 139650057355316) (lf 711652314142883974) (lf 711652314142883974)) (lf 139650795946142) (lf 1144036915530088606) (lf 3277079)) (node (lf 10671579287) (lf 12101424440460528091144) (lf 9076870068535266394310) (lf 3457353)) (node (lf 129204361715875) (lf 7449862223) (lf 13503516619794991923246) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 1089543) (lf 1335431) (lf 1335431)) (lf 129754184655018) (lf 941365585509941392) (lf 17248936169)) (node (node (lf 1319057) (lf 13422960712) (lf 1319057) (lf 1319057)) (lf 11584834533905444192282) (lf 122610379350219) (lf 140204310388959)) (node (node (lf 50031738707987) (lf 136353804124246) (lf 50031738707987) (lf 50031738707987)) (lf 1017924579749298371) (lf 6778806307) (lf 3457321)) (node (lf 15235113123) (lf 58829979623499) (lf 59930565173291) (lf 3359067))) (node (node (node (lf 188423) (lf 14630469637) (lf 188423) (lf 188423)) (lf 12819226795) (lf 120960776175764) (lf 679987)) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (lf 499765) (lf 761885) (lf 3260675)) (node (node (lf 1946378261) (lf 139654620758136) (lf 1946378261) (lf 1946378261)) (lf 56629748359235) (lf 1876069) (lf 3506485)) (node (lf 6912548903) (lf 1679437) (lf 1071986469458493610) (lf 3408231))) (node (node (node (lf 9887797121271134814212) (lf 10201653272) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 483379) (lf 1108007568621101206) (lf 25233924184)) (node (node (lf 1237015) (lf 15435874344) (lf 1237015) (lf 1237015)) (lf 4228341791) (lf 69825364451359) (lf 3326221)) (node (lf 4228128799) (lf 8486430125394151096454) (lf 61029808365607) (lf 3473729)) (node (lf 1400875) (lf 15906611405) (lf 15906676941) (lf 3482023))) (node (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (lf 3422871575) (lf 14564384921) (lf 25502253116)) (node (node (lf 18143619768341) (lf 125356808634426) (lf 18143619768341) (lf 18143619768341)) (lf 175926021685296) (lf 6376104017) (lf 3473689)) (node (lf 14966579351) (lf 128106595147973) (lf 9076870068535266164902) (lf 3293515)) (node (lf 1053937981860438178) (lf 14966989007) (lf 16040943791) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 10200743941) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 6107586627) (lf 17248919729)) (node (node (lf 1543675923) (lf 14630920282) (lf 1543675923) (lf 1543675923)) (lf 104466155389082) (lf 122060556427466) (lf 1153061708850118878)) (node (node (lf 102815008792731) (lf 128657491050586) (lf 102815008792731) (lf 102815008792731)) (lf 55530505183301) (lf 7181459523) (lf 3195179)) (node (lf 55528894275619) (lf 12175328519692063703115) (lf 13355938164705535279146) (lf 3375457))) (node (node (node (lf 1237127) (lf 15435874309) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 52232641372183) (lf 17114800375)) (node (node (lf 29139004497941) (lf 119856968712216) (lf 29139004497941) (lf 29139004497941)) (lf 4094074909) (lf 1826911) (lf 3449251)) (node (lf 6241361941) (lf 56630687883331) (lf 1603336999258325028) (lf 3424567)) (node (lf 127005338427555) (lf 7315529805) (lf 7315742821) (lf 3539303))) (node (node (node (lf 1286277) (lf 12080701492) (lf 1286277) (lf 1286277)) (lf 3959840787) (lf 5973401673) (lf 136905775456441)) (node (node (lf 5838675991) (lf 102266661453876) (lf 5838675991) (lf 5838675991)) (lf 8523341871) (lf 140202699612375) (lf 3293455)) (node (lf 6375596059) (lf 1646665) (lf 1612345298024710182) (lf 3490115)) (node (lf 10994520702001000833058) (lf 5436465223) (lf 69826438324327) (lf 3473779))) (node (node (node (lf 1433735) (lf 16644104312) (lf 1433735) (lf 1433735)) (lf 170428463366166) (lf 16711885001) (lf 208914457788476)) (node (node (lf 10330573015638421454856) (lf 139650460008506) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4765294659) (lf 6376005665) (lf 3195163)) (node (lf 270367) (lf 128107132035269) (lf 128108608659657) (lf 3211601)) (node (lf 1417261) (lf 16040714443) (lf 17114718415) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (lf 7315267629) (lf 1712209) (lf 140203773485263)) (node (node (lf 927837191354318982) (lf 327697) (lf 927837191354318982) (lf 927837191354318982)) (lf 16644513944) (lf 1794139) (lf 210015244501054)) (node (node (lf 7969822190145161576596) (lf 128656283091016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 97322144410151951708749891) (lf 1585318752055590944) (lf 3227941)) (node (lf 88521290481808) (lf 7969930299079227113608) (lf 15638241481) (lf 3342675))) (node (node (node (lf 303109) (lf 12080685108) (lf 303109) (lf 303109)) (lf 7449468967) (lf 14564237461) (lf 1153052362330144944)) (node (node (lf 3422740499) (lf 15704342545) (lf 3422740499) (lf 3422740499)) (lf 33539064504365) (lf 122060489179290) (lf 17249067257)) (node (node (lf 102815008776339) (lf 136354743648356) (lf 102815008776339) (lf 102815008776339)) (lf 15369543875) (lf 15369789603) (lf 3244337)) (node (lf 88253503491431971867082756) (lf 129207314784459) (lf 130307900137643) (lf 3375461))) (node (node (node (lf 79790579942186610048679940) (lf 16644087928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11215841098488869093392) (lf 12617996333166656798742) (lf 16577781975)) (node (node (lf 99516339626131) (lf 139648178307096) (lf 99516339626131) (lf 99516339626131)) (lf 8523341883) (lf 6376054863) (lf 3211529)) (node (lf 10805813397) (lf 118211393167559) (lf 130307766132933) (lf 3391803)) (node (lf 22542605918217) (lf 14832738507) (lf 7315693613) (lf 3195245))) (node (node (node (lf 253969) (lf 14362001415) (lf 253969) (lf 253969)) (lf 1387141674136125460) (lf 66526426882073) (lf 136904835801273)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 139650796044462) (lf 140202699579551) (lf 3227925)) (node (lf 10805829783) (lf 48933166948361) (lf 128108608643239) (lf 3375433)) (node (lf 129204227498147) (lf 7449731147) (lf 69826438291535) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 11879686315) (lf 14027448525) (lf 9372022478413690945710)) (node (node (lf 401425) (lf 12482723857) (lf 401425) (lf 401425)) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 141304358887647)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (lf 13624729795) (lf 6913040483) (lf 3375401)) (node (lf 3422871587) (lf 8560262142083443753096) (lf 1925227) (lf 3473751))) (node (node (node (lf 1613957) (lf 13422862408) (lf 1613957) (lf 1613957)) (lf 12819243183) (lf 14765719700) (lf 1153051262549885104)) (node (node (lf 82814444134824463330082835) (lf 17046683665) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094124061) (lf 6241869901) (lf 3195139)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 8412634141899923931268) (lf 15772442819) (lf 3391797)) (node (lf 56627600613411) (lf 129207314768067) (lf 129207851638955) (lf 3506533))) (node (node (node (lf 368657) (lf 1105937) (lf 368657) (lf 368657)) (lf 3959857203) (lf 122610110881943) (lf 3080313)) (node (node (lf 12147957909) (lf 14362001448) (lf 12147957909) (lf 12147957909)) (lf 8523341871) (lf 8523603999) (lf 3244301)) (node (lf 1302559) (lf 127008023044291) (lf 129757741859012) (lf 3375425)) (node (lf 1333088032240467976) (lf 15906513101) (lf 15906726061) (lf 3285391))) (node (node (node (lf 647199) (lf 15301640199) (lf 647199) (lf 647199)) (lf 12349513876) (lf 66526426767385) (lf 1121531562716496056)) (node (node (lf 963857191877664902) (lf 109963645616186) (lf 963857191877664902) (lf 963857191877664902)) (lf 1144019321196232862) (lf 1144036915530023070) (lf 3375385)) (node (lf 12819095707) (lf 12101460469257547055112) (lf 9076870068535266394278) (lf 3490121)) (node (lf 129205167055019) (lf 100949364644900102929465414) (lf 16040943847) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 1187845) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 6107619411) (lf 16040927409)) (node (node (lf 1450129) (lf 14362001425) (lf 1450129) (lf 1450129)) (lf 105015911211163) (lf 122610379350171) (lf 140204310388927)) (node (node (lf 10404224882845128286226) (lf 139652339056726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1613893) (lf 7181492323) (lf 3506473)) (node (lf 124256223805603) (lf 58829979639883) (lf 61030076801067) (lf 3391835))) (node (node (node (lf 319495) (lf 14630821978) (lf 319495) (lf 319495)) (lf 16040452267) (lf 1761367) (lf 203416228479026)) (node (node (lf 84672462880915) (lf 102264782405656) (lf 84672462880915) (lf 84672462880915)) (lf 499757) (lf 14832853197) (lf 3326211)) (node (lf 4093911069) (lf 47834058006599) (lf 59930162274341) (lf 3522869)) (node (lf 6912532515) (lf 5167996997) (lf 1062978719843958954) (lf 3424615))) (node (node (node (lf 1286289) (lf 327687) (lf 1286289) (lf 1286289)) (lf 417827) (lf 1108004270018969750) (lf 141303956300009)) (node (node (lf 1677910035) (lf 15704342568) (lf 1677910035) (lf 1677910035)) (lf 8523341883) (lf 69825364418639) (lf 3162383)) (node (lf 6375612447) (lf 8486466154191170060422) (lf 61029808136231) (lf 3522881)) (node (lf 58827831877675) (lf 8707854109071898132676) (lf 15906676909) (lf 3359091))) (node (node (node (lf 1433745) (lf 15704342535) (lf 1433745) (lf 1433745)) (lf 170428463464486) (lf 136903762043081) (lf 25502122044)) (node (node (lf 48929945346069) (lf 126456320278586) (lf 48929945346069) (lf 48929945346069)) (lf 175926021685280) (lf 6376103969) (lf 3490073)) (node (lf 14966841503) (lf 119311039013063) (lf 9076870067985174806694) (lf 3342667)) (node (lf 1053944579064430763) (lf 16040730831) (lf 17114718439) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 10201636888) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 6107586579) (lf 17248886993)) (node (node (lf 1812111379) (lf 15301640209) (lf 1812111379) (lf 1812111379)) (lf 12550750362) (lf 999920078253801626) (lf 1153061708850118846)) (node (node (lf 120407194837147) (lf 136354072559706) (lf 120407194837147) (lf 120407194837147)) (lf 11953832472922519257092) (lf 7181459491) (lf 3260715)) (node (lf 29140078370853) (lf 120410416455883) (lf 13355929156955920744490) (lf 3408225))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 12617996333166656897094) (lf 16712130791)) (node (node (lf 10182728842672787832836) (lf 125354526933016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1564735) (lf 6376087639) (lf 3482023)) (node (lf 6241624093) (lf 56630687948871) (lf 1603340847750348836) (lf 3473719)) (node (lf 95668720124038) (lf 6241755205) (lf 59930565189677) (lf 3359083))) (node (node (node (lf 1417373) (lf 12482723847) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 8120901719) (lf 136905775325369)) (node (node (lf 5838659603) (lf 109963242962996) (lf 5838659603) (lf 5838659603)) (lf 8523341855) (lf 122610245099679) (lf 3326223)) (node (lf 4228112407) (lf 44535120453701) (lf 1612349146650951718) (lf 3178821)) (node (lf 10994736874783114616866) (lf 6376005711) (lf 61030076833871) (lf 3506547))) (node (node (node (lf 1695879) (lf 17046683655) (lf 1695879) (lf 1695879)) (lf 1396149972701069334) (lf 14564270233) (lf 2089087)) (node (node (lf 10330573015638421438472) (lf 117661166649416) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 5033730115) (lf 6241853473) (lf 3244315)) (node (lf 2214830105) (lf 128107668906181) (lf 16712016103) (lf 3342673)) (node (lf 3020251173) (lf 14966972615) (lf 17114718383) (lf 3473789))))) (node (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (lf 4094009381) (lf 5436465225) (lf 140203773485231)) (node (node (lf 1187857) (lf 1187880) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 52232909905947) (lf 1720444884026638398)) (node (node (lf 7969822186296669536392) (lf 136352864600136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 13356277955) (lf 1585318751787155488) (lf 3309861)) (node (lf 1335331) (lf 8560226109437932765320) (lf 136904835899593) (lf 3359063))) (node (node (node (lf 565253) (lf 12482723845) (lf 565253) (lf 565253)) (lf 7449600047) (lf 14832672917) (lf 1071986469257216176)) (node (node (lf 5570224147) (lf 15704662122) (lf 5570224147) (lf 5570224147)) (lf 33539064504349) (lf 1810525) (lf 17249059064)) (node (node (lf 120407194820755) (lf 139653278580836) (lf 120407194820755) (lf 120407194820755)) (lf 13758963909) (lf 15772475619) (lf 3260721)) (node (lf 88255274378863047984037892) (lf 120410416439491) (lf 131407411962059) (lf 3391845))) (node (node (node (lf 684626317392527492) (lf 17046683653) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702701) (lf 12617996332616565440534) (lf 1144050661371723990)) (node (node (lf 10537312403) (lf 12080021544) (lf 10537312403) (lf 10537312403)) (lf 516143) (lf 8523604055) (lf 3260681)) (node (lf 14832378013) (lf 127007486189767) (lf 1062977070778040516) (lf 3440955)) (node (lf 26940786663433) (lf 15906480331) (lf 13429720636300764741676) (lf 3309933))) (node (node (node (lf 385041) (lf 14362402902) (lf 385041) (lf 385041)) (lf 1387137825643986964) (lf 8120901705) (lf 1153058410315186392)) (node (node (lf 118208171548823) (lf 128654940913716) (lf 118208171548823) (lf 118208171548823)) (lf 139650796044446) (lf 1144036915530088654) (lf 3277077)) (node (lf 12819112095) (lf 12101460473106039095364) (lf 135805726957799) (lf 3408201)) (node (lf 129205167038635) (lf 6375989319) (lf 69826438291503) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 15906218155) (lf 14027448521) (lf 16040960233)) (node (node (lf 663569) (lf 12483436602) (lf 663569) (lf 663569)) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 141304358887615)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 15235342531) (lf 7181475939) (lf 3408169)) (node (lf 11476983971) (lf 1663051) (lf 61030211084331) (lf 3490135))) (node (node (node (lf 1105927) (lf 14362001413) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 14497120404) (lf 811091)) (node (node (lf 10134659219) (lf 17046839422) (lf 10134659219) (lf 10134659219)) (lf 4094074925) (lf 6241869853) (lf 3219847)) (node (node (lf 1286173) (lf 136355146301546) (lf 1286173) (lf 1286173)) (lf 1630279) (lf 15772442787) (lf 3424565)) (node (lf 3154452519) (lf 981897982156300482) (lf 1071986469458690250) (lf 3539301))) (node (node (node (lf 630801) (lf 1187975) (lf 630801) (lf 630801)) (lf 3557187619) (lf 1108007568621101254) (lf 25233924184)) (node (node (lf 12147990677) (lf 14630469672) (lf 12147990677) (lf 12147990677)) (lf 8523341855) (lf 69825364451415) (lf 3260685)) (node (lf 2214846491) (lf 127008023109831) (lf 129757943210180) (lf 3408193)) (node (lf 1333091880732508168) (lf 14832738501) (lf 130307900350669) (lf 3309935))) (node (node (node (lf 647215) (lf 15301927012) (lf 647215) (lf 647215)) (lf 12349513876) (lf 14564384969) (lf 7315628093)) (node (node (lf 963857191810515078) (lf 117660227125306) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228358177) (lf 1144036915261587614) (lf 3408153)) (node (lf 14966579355) (lf 12101460473106039095304) (lf 8781695141208057757862) (lf 3539273)) (node (lf 129205167022243) (lf 14027448523) (lf 17114718443) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 1089553) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 5839151171) (lf 17248919785)) (node (node (lf 1712273) (lf 14362484822) (lf 1712273) (lf 1712273)) (lf 12752216234) (lf 121510733373595) (lf 140204310257855)) (node (node (lf 10404368998033204142098) (lf 125358956118106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55530236715075) (lf 6913024067) (lf 3522857)) (node (lf 29139809902627) (lf 58829979607107) (lf 13355938164705535475786) (lf 3440987))) (node (node (node (lf 581639) (lf 15301640197) (lf 581639) (lf 581639)) (lf 12819226791) (lf 52232641470487) (lf 2023651)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 499741) (lf 14832853149) (lf 3350935)) (node (lf 6241394717) (lf 56630151028807) (lf 1603340847750594628) (lf 3359031)) (node (lf 6912598055) (lf 5436448837) (lf 1071985919098699946) (lf 3457383))) (node (node (node (lf 1417361) (lf 1105960) (lf 1417361) (lf 1417361)) (lf 417811) (lf 1108007568553853078) (lf 141303956299961)) (node (node (lf 2080579607) (lf 16643981352) (lf 2080579607) (lf 2080579607)) (lf 69823216705583) (lf 69825364418591) (lf 3211535)) (node (lf 2080595991) (lf 8486466157489772093574) (lf 1612349146651181126) (lf 3547567)) (node (lf 58827831894059) (lf 1695823) (lf 1067481769849749676) (lf 3391859))) (node (node (node (lf 1695889) (lf 15704580202) (lf 1695889) (lf 1695889)) (lf 170428463464470) (lf 119311441666201) (lf 208914457788476)) (node (node (lf 10330573015638421454868) (lf 128655343566906) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 175926021586976) (lf 6376071249) (lf 3522841)) (node (lf 1318945) (lf 128107668906183) (lf 15638257893) (lf 3440975)) (node (lf 1053944578930204834) (lf 13893198023) (lf 16040911055) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 327685) (lf 1089541) (lf 1089541)) (lf 4228243499) (lf 12470404365078690807826) (lf 17248886961)) (node (node (lf 3422724115) (lf 15302008932) (lf 3422724115) (lf 3422724115)) (lf 104466155389082) (lf 122060556427418) (lf 1153061708849987774)) (node (node (lf 102814874558611) (lf 139652607492186) (lf 102814874558611) (lf 102814874558611)) (lf 11953940561512599404548) (lf 15504023779) (lf 3309867)) (node (lf 55528357437477) (lf 129206509478091) (lf 131407546245323) (lf 3440993))) (node (node (node (lf 1630343) (lf 15704342533) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 103366625961301253300994070) (lf 16712130775)) (node (node (lf 10182836931262867980292) (lf 126454038577176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 516155) (lf 6376087631) (lf 3514795)) (node (lf 10805813403) (lf 98531217821735768159698950) (lf 130307766132963) (lf 3506487)) (node (lf 126455045701766) (lf 7315628109) (lf 7315742797) (lf 3391851))) (node (node (node (lf 1679517) (lf 12483354682) (lf 1679517) (lf 1679517)) (lf 33538661834789) (lf 5973401625) (lf 141303956185305)) (node (node (lf 5838725143) (lf 117659824472116) (lf 5838725143) (lf 5838725143)) (lf 140200551866543) (lf 140202699612367) (lf 3424531)) (node (lf 6375596055) (lf 48933166964805) (lf 13208364209366475784230) (lf 3227973)) (node (lf 102816082665643) (lf 7449747535) (lf 61030076833839) (lf 3539315))) (node (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 136901614280857) (lf 16711884953) (lf 69826438225983)) (node (node (lf 101715094462613) (lf 119860189937736) (lf 101715094462613) (lf 101715094462613)) (lf 5570601027) (lf 6241787937) (lf 3277083)) (node (lf 270365) (lf 128106595131529) (lf 15638257865) (lf 3162451)) (node (lf 7315234859) (lf 16040714439) (lf 140203773485287) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156a55fc887034209ac4454abd81f61cde39b88050dd92aee2388896957311ec4494ab7910e06844458533012a09ac331866515111ab63f986ac956b060417c4ab382fe258e4b180709563025c04a805900ae17d42eb8626955f081c10082f8955b092c13b4aab8bb629ca554c0bb04c92a9e0c08506954b0a8417a4aa3884609c2550c6c900a52a7e4a287e6953b1f94355c6b90fee253a354c6ab0d512a6e19c843c95330acc33a4a9780e217ac36d87990f9d07560ea81d9091a122c0878113072e0e4c4ae4a9593b214e23b8c7f10ee12a4e361880312a12a461e683c90a8d2a3e2fc8a8d837615b253ec34f14f92a2e00d834d0ad615c42fc81bc9513015c02c80970bae18b2543c04301f92a16238891486eb114c1ba845695070d1c2b54a818afe15b239ac2bf05e91b7639a86dd0c9929fe50a864a8ed71f4c3b54a7d8bee15aa4eec0250046092c4ee864e94f7147c2a54a6d94f6208c35d80250046193453687e494f71af440d8a79819a09c253bc2d5147d29d641f85bb106d29ce165868294e311fc3354a6184fe19aa4f5c27f0cd126d6338872d93aa1fd235dc8430d761af440d8a6110460094011881f0496099c39686b90e1e26d423f86670c7a18ec41d884703660b2c4f54a078bde263a4dac0250042281a35dc8430d76298441180250046092c133872b0d86200c4da8a6f898e29a2536c6b90e5a092c13346bb908620bc530882301a60094011824b04ce1cac39786c30d76200c3fd863f134212ec534884709b620cc535c2b3139529a61658684936f0ce42638a3f136e10f2533c7e90f151e1e402878694cb11fc3364a07940e0732531c9a70f49298635e89a31035297e28a8a5d8672155a52dc5210c712966151828c945b0f745164a578a9a1c3621382708dbb1b043f746bd8d7a210c38680230042193c3f686bf0dea294235bc0710d6e1b7235ec0db0d792806154828c935f04ac25247139076292441b46bd905e11c4417870d01a6008c01087130d7a1bcc52847138c7e1154197802700421c4c3b5836d105626bc5004a55860e0d4a529c5e50d0129460c080fc8e1b036c3864a218ba6018a508ca210fdd1c363868a10949f200c3618a4d8fc61932510c1cd0e2f1b0438b4a1f8b92189a388c7e90e2128264ea87a48e1b20bc31f881510221c3450482bd0596211c34f869d09ca138c2fe8084941328245108846941311640698a09143d1c3641780d30e1a0b2c4da4a4b948a19d2386c70d136b1a94423470d8c7e1c344da883a8e1b18fc40f81b30e1929260138025138d291e1948546948b250c3974a438a1a155a520c50d0ab528fe2638684947b28a43874a3b89c628e6304869a946f0d242b54a35846e0212519c6bb0f3d28c62be8666945f132c2838a2d87be1a02500c02500422802515c7f90e5928a63fc87a6944f1fb4512c7a30de9288e4d3879a944311ac421864308b2199c23485891055287e31f870d934212ec34280250042200c361870d14012876194854a936b11a44da455f8bb6157a50dc3270851286639b88050e99285e3268a158d761f9a37cc7f10df1284e3f387e90ea1282631f8a090ccd26be4d7883b0366207a508c46b1085283e34283eb0d05283631f89a0941701c408b86d70df71fcc37d4a09903e281e0d9857d1075281621e83e90d01280e36188030d0928060e6881e93ff0a8c33a49fd8d7a1c4a4fdc3ab094927e62fa869c93ef19d44fac7e513e71fe43fb49f188e219b24f7c4710cd527b623a866693d70094011824b04ce09d44f4c9570e55279e260868493cb12ec22949e389ba115a4f0c26713bf1b0439a49dd8fca1fe4396826693b70cbc22a49d98f561cc24ebc7e313ab201440149d3934e1f8a4e8c53b139f261432849cd89b6115a4e5c4ab0ce9272619b8556938f143429d470b8fc21c2a4e2c28b0e871b0c3a149c3865e26c24e0c329071926fe2bc86668edb1afc3b649bd8fd6194a4ddc47b0ccd26e619e843d07d6155a4dbc78b0fd220224d9c645136526d641589b3869226c623784549307260c39649af8c8a0d2423a8454935b1bfc38ec7cd0e3926ae12682a904c526a612581b304ce156c39589a7900a1ec24d2c50d0a71268e066827f04d926862388452933f092c40188090d861aec395874d0e76099417a80f304ed26762a5854907a21754031499187fe26424cdc1ef0b6d26662f685b6932f18f431c49958a1e16ec2cb49938a1e16ec4a785970f7b1fd440287bc932308ec042498f8c761a9434d498d8a5600724c5c2df053126260ef829a930f149431c49858f4e260e3fc87e49303037c06e897892ff09d42ac897d8e7a25ee3e987b692f306d40db8949929200224bbc64305c213943514975853205d424f47ab8d7a1eaa4b9c0db04ed25c60d9827492df0b8414c496d8d2e18e24b5c6b90e5a09924b4c64112cf149c31c4965846e06524b1c6d70d5f014c35786ca8d531aa400449618a5a0eb42da495f8a5a14bc00e495d8012014c35487f10d91256e13a89598fc6255e402873692ab0eac4a9c4df0935254616a8682929f0acc339494d8692113a4a5c3a70625252603886ad0fe61b5a4a3c6d700e1251633889438d761fea4a0c30b061216ba49fc32f0ab524f6064827092770334217493988ba119c47e493788ba243249ac02b01620504096807300c5) (ReplayFast.packedGroup 6 0x2e8e31f8453016601dc02c8ba5057a0b545d1888e974b18fc22980b301a619f403a807300ee016417581811746223c151825305ea286413b4ba38f620a7c31c85ad09492e861258b9715312e664af830f15c52c662868b188ed31fa43b447b78f6e225a4a6c46f12991ede3db88af094e2e643268097012a1f943f387f90fd21fdc40486710b722e7e31485d914e52e7604b80950b7218a431685ed0aee229c2dd889e9737147c31c4b998f6e19243534b978ff61cec13b426d819209b23a0c7570e812e4e06984568f6f190c5bc8a2300e6213c03b80590c9a1fac3e987b7172617642fa8b490bde228c2ab832f089e115c23980eb172b00640598ae29727288c32687e50ff21fdc2538b65171b27fc5c64b918b5a0a7a5c7c6450c712e3635c888e9717125c14c4b89949e1a024a6c64512992e1e4bd878c970b025c048884f00ee0e2c1c6832106b12e0e4048a68961b1ed45864a318c7a28c25c0cb050d012dfe081888296fb025c04a85b90b76189c2f688a696f719144b34b7980aa016425c4b778c9a1f945bac7f90fee2a625b9c46d0ca52dc659889fe9383161c04b809113812dbe572855896db15e42a44b6b8c8218e25b4c643089d2d9e321863894ff20242338a7e96cb190c34d4b6384ee260413a46d98db201c25b0c5d90bea2bde5a48af6953f2a7c3254b5f8a4215325aec9f50c952d6e2bb854696b31f4c3db855696af17643144b5584e2222a52bc9590c9d1b0e3d187a08d73016402a84b90d861a2c31c86c30d1e288c4c788ab0c9a129c42788190fca1ae43fb8b55114e19c42dd889f14ae1494291829d025600725aaca23109e20644af812b094a2d4e2d6829c8f6300640958ae28d871a9436147a7852e16a431c46c39446213c02c8055103222ac25c8b530bde1a8c31b86430c820a5c14c8897114607bc24b812b08ba00742d7864f0b7217243f187e5113e1b0c35c850d0f621e9c29b83150626221c1978ac096a70a5c52bc8a7094e01d402b81f3032618e4321889708ba193c3f286b90fee19c454c85b90b76222c52b889e96a31ef42cc4b398126024413f847f1671292e5258262969f06045768b4b969e140a5a2c5b90a912cf6154867496471a4c2d74b158a422a26194854c94472cf45918897094e01dc0398a230d221a9427488ab08ba125432787e50d721fdc58a4a23894e2c8c44b8b3d0976025c04a8a2311562a24314864d0b722a7a544c5d90bea17bc5a488a3114e2a2432687e30fca1b0c35c87b10fee155c338833916952a2604b8095012218b454485b90ce21fdc35c87e50c9e11642308b44944718ec5a885d90bea17bc5a488a3114e288c4434b4f8f0e1e6a511c1b3169e199c22c847f08f6220c44981810672140c511855a969f160c2ac889f0f6216ec5a74b51812e025431586290afa160c2c485b91146227c44388930366143419c855b0f622d3e36187f50ce12d3645385ef0c512d2e2dd88930b0a227a5a4c5f50bde228c28a88a6968f01dc03984ee93df18fc4f74b3789762932575c097012a2cda526caeb14992d164e08892968714345604b418cea068459fc80113be098a591cb23167b12ec253807700e613b424a8b3b915e01d403982eb14d2200c36187f5162b19d41518b14967303340854b378c5a18ac2dc85d90ce22cd6396868096672a7c3264b31942e1fea597c5030cea2cb64f9879c965728cc4414b298a5e18e24edc0d313b52c9e1258262963f02dc58f4b25850a09ba591c05500b2136c25c4a3388d628ca590c283019a0a1258fc315085d2c7657e8638963706844d24b19834214ea58bc47914c12c5614c888e962716e429b4b118692160423a838a961f06042814b0d8b0e227c443850d161706cc2ac4b0984ea2c1e404873b8fd21cea582c80916071fa43da4b018a4e16ba57fc78f0f461cfa57ec017003214c257dc7890ff21f5a572c1b3110d263642788190a522632519c1810c9e140c51987e695731e1c3f14ab1914e143c35f8add0b7614e43d286c30f622b942998097012a1a94558862b114617642ab833915712b9645788a715ba1afc2878533098e16ec29c87a50d86200c04b809500b2015c34085d70bb2189a56ec6bf114e143c57d88af0b122b94449853914c62b7257dc58915f527a64f4827695f7224c35f8533114e016402b86a50bae143c04b80950c5a18a42be85d911460ce42ab87b10d861e9457cc5bb0a712bd635f845915ca2bd445588a70a1e1afc02c80570a66175c04b80950a721e9436187b1100611ec2388893112e2be432f86270d4a176456c4af980b2015c29985d7114e143c04b8095151218a42be85d915ef29744514af5914e2bce2878af1939e14e2577c9850a712b762be8add11452bb606d844095d71b0c4018a6895d3143c29c4ae78762126a572c5bb114d2b8e1d884a495c30b144f349cd8c86273256fc80f0eab0bd4360c6c10ea92b7619c8adb8bb6155a56cc8af15af131c3404ad5816e09c2569c1a1110d2b4612982769287250c3d44acf8fca194a566c3390ab52b1e2ed8558957f09d455bc1c305e51afe44381a111161afc37aca7911051afe44381a1111609c455b88ab08b22afc32887ed0d7e1bd405b80db158d2b2e18d85369593105c3544ac788b2060407b4ac5857e09da55fc89708e62afc55b8284958716ec3394ac18366)) (q (ReplayFast.packedGroup 6 0x1f1238dc7f30e351c0e3f987028dc71fcc37146df8fe21b7a38cc7f10e311c263f887088eef1fa43bb40ad8fd202b23c2c7f90fad1e0e3fc87948e8b1fe43a2475b900a1d6a367c8050d9d1d5e40287928e931d5c3a446f78eae1bda182c7a306091e063d1878e8c6b1f7c31a477f8fba18d23bbc7d90c691d6e3ea86348eb31f6c31a441f8f02107a36fc77f083d1b6e3c2841e8da71e0c20f43ed8eee0fb2182c75b06091b3e3ac8304815b1b7c05640718db601c2029c6d300a51b3636680528d6b1b3c02940098d6a0022359c6b300111ac63588008933714bc4cd4bcb88c22f2a531c50d14c52a2e00a8a8a930300cc4c04979806a25e25dfc50d177d2e1623d8b848abf14542af49f98c8227e2547c52b151d295622e864e81c300cc07049998a4e2662122c08d048902f601180bc817f008c05f41a5804a06920d3c025034d06e601a81b8867f00dc19f431d804e0c72022c0210089030601180c08817023c20542e78c7e0b9a1e6c0970799287e2bb8a1e932300fc52a4359807e0d621a8c03f06a10d5601f835486af00fc1ab4353807e0d4a024c0390091104e04b841281a300ac0684249812a09220c2c0930309011e01c8046865b00fc4c840eb807603aa076c03b01d9070601e81c0837b00f40de40ef807603ba0c1c093030506fe01e81be805b00b41964add87862b72607c46515d930360c082f498170eac24d4c09875616d2603c34f0ae91f4e1d584028f871f4c3e147f78fee193a53ec64514f928de3228a3697e7098c397c7e90e5d1efe3fc87be8daf18ec34e46cb97ee178403886d70fe61b2c5f985c10b7e014a602c1df04791fde3fb87e4980705bc14c4c018b9617340314bff83ce0a5a5fec13b0ce92fee1a784028dab1b540384bf9841e07ca18fc36f06e20bec18f4bf789662fd615d867497e719cc33882bb057212c40294bf1844e089413a4bef85ba2fb6266868497d702ec15d826497d318cc13c46d180a61e643684be78496036c13c8aff08892f964f9878897c7034c13c46ad8d5a00225f0c053063a1b343afc7e10ebd2f7e10d821904e92f763198aec97b7063c14b4bd98a4214940f9829697af12ac33847f78ff21fdc3394bd58bb21a8a5e9c5db0d012f460f78296979f136c3514bcd944e03ea510c5d51441268603886d50e411ed63f487b50ab10b9e0b8817513410b96173807f05c92f2e19c8bc98c962ae42224bc78ff61e7c2598675026a140a26bc2dd09ae1a125e2c0db08c6110a5e1c7b50fd220243414bc19306098a5dfc64d13a6156a5dec2a311ed0f361e684129777094c15f82748faf1f5c31a497f836614544bf4a35807a28d25dcc5fd176f0b7c34e4bb5805600b42174bb38b06153a5d8c47108592bee0d08afb16352ebe43d808496ff05c422b4b598c76190c4894b3b8a1a143c49446d58fe21b5257dc9d904c52b7618483b09563247423d88fe94c7155c531853692bf18d457d843c8fcf00ac01684308d93228c36488af0c821e2c45587b71446129c2fa869b08ba192c3f287f90fee2e32364c78b1156227c3db8087102a129c22e84c70c961f943f387f90fd21fdc3cf88090cea19c4280850315ae28fc09a820b0b76170c516822700a617ac36487cb8fe21f2a4a2c24d04c51e2e3db8add1146288c253878b08b211fc23d888311260ce44a2865f0b06227c2868ab112be281c45784c7161d257e3cf879d0fd21fe43da87f70aae176459d494596b2025c04a86a5131e18b42dc89450f6a2d82401c24b12e51e2e56e87b71446129c4af85830f1622bc3cdc63b0d4a199a3c5c4a714461edc56e895f0b06228c21a8b8511260ce422d8097012a024c048807500ee19f42638baf0c4e17643068ad70a42202440185470fd22014213878b0f36111428180d303022dfa5d7c5b90b92229c2ed89b515ad257e21a889f114614345c288930672257c5d78556970b16245c24baf8f661ed43fc87e90fee202456b88af131e17bc4538bad8b7619c259dc097012a18a42dc867092bf17644c788af1146025c04a895f175a189a4afc5d9131e22bc2ed88a7098e025c04a895f16762eb62dc86710fea2eae402880314dd2cee5d3862892bf16244c78819109e01644af852d065a10bc0588b3a975306a42ad4ba78caa18e25d2c5b90a992e8e0f7829c943f025c04a85ed143d270623d89c0973317fc34d4add95ba2bae293899695bb15f456e863d0f6e129c33386a5115e131c575880710061fe440287f70f362a644458b391106117c5874aeb8d4a29bc4574add8f6e2bac2bc8add113d2bae22c87b7094e2bac23f88830d4a2d6645784c70302140c3d0c7a10f46203453447a98fd21ea2575c097012a18ac2fa88af0f6e129c2638aea8de31fa43784b0d96b2202a3dbcb0d0f6e2aec4554b0d894e2de43db88ab1446225c31f84531746113c04b809500ea01cc02b80551032213c03b8059174a039431c8b99131a257c187812d11460d4c45389c1113e175c2dd86710ff61fa4586860d0b12189a586c8970f6e22ac31f8a230d72199c5b285d916192e665cc8638974b18fc22980731032213c03b805901d602bc217863f08a600642278639172a14841968373050219b25d1cb790f6e22ac51188970c7e114c03a8073109e01dc02c8b39110603ac0598ba3115e18e45ca84a50b4e1a8c5b286b905c5) (ReplayFast.packedGroup 6 0xa2c51f86830d0a065c04e8221099a045c37e86ff0dca1c7405e81dd0b2a1ddc369800319d622a4676c46b0ca1334e242824d05522cf425384b119a633b43428809100e1cbc39d87450f2e0a34665815704ed33b659e8ced09e227744214cef8a0e03ec021840a99db2cf42788ce719d2193c43c4ca997ee1fec3fa872f0e8632a2675c4cb099a09341548ce90ff61fd4397874313aa0994146828b0d0602e45054ce98996133412682a9167a19cc25889c50d5e1b444a387c719d21a0c40488070e5e1d14665828c99d3093415485e304420a2c2e387470e5e21024e2c24d1389339e12682a90fca1f8c4f98a2b0e8a275459e8bf7051a1a1425884cd199533963ff86c30a0532062588c8099c702f4670c09b0832110266fc005017933762ed892a99b7101c2834cd9816e2ec235ec47108fe22e22c9c59303b9008601180210d7a03e266bc3a508253356194854e945b28b42824cd3849a0aa44548ca1113a334c22c846719a22242669c089011e193c3f287eb14561dac13280b708620c541948371112133461948428999f2514152819712b9333620c80a30881332e12682a504ca1ad404e86ff022d260e4c1864e9993054c2814cc78df22a824e2c2a503fe27143954a0589aa281265bc4cb196d331628788e6998715fc51b4cc18a2614443564cbf831e07c24f2c739100e09dc34280d313c932d62408cb4997b022404681d09977043424f4cb98442258a62dc27717e2316c0704cb7945a14024d6c117135a077265ac5870ccd27b631f89ec996714bc0f285b099630a84657c17b05e932b606d88b099570054008803c99530994099828c8e371c6c4a34c898a3e17246444ca78a4217442a64ca580860dc2651c51f191132860d086dd1289327e0d0853c993b1cbc50a82650c9e02dc22c842c8263203c36088070e8a2024397824d058a0a840984a0b8442282a636c09d18d9326e1fc8adc993317b42b542a5849a0a9264bc63f08f2160c3334c958ed61bca649c4bb01a62832648c41d0d61323e0e18c4e867f0bec19f4c8d88e218fc3334c8b914221c44b1435f830203ea1aec35f06ba140258fca29145614ec58f82669527193454987e2991315dc2a44c878bb62542642c1b1035a25223aec1790daa1d72641c5db171112a62548c8188121402548ca9108250a961528c7f833a098a63ec1b3158d31ee3b88aa08f2f008c012826683ab1d1c3cb81d5051531e6360880e98ef11ec19480b7085d31d6203896298e706cc6274c718482258a637c5830a9104c6132828d181a0bd4098809d029e31b608b80bd0dca1bf2635c2d504ed31a6194890898cf293c5a14c65942a2952567c32506252afe3c28ace85af09345a18809101e1cbc39d86c1058a0a8455f894481eb0b6416b896281e703cc07a85028d6702f435986e698c715f43344c61817a099262fc08f0116141a44dc89b002a0044009879498bb054405181310229316e37486d898b31e144034c5780121d8a62ac4bd11dd314e47084bd11bd314662884c1098e242a628c915097a247a627c25304e931360f085b2989712ac48e4c4991ee0afc146437986f20df43134c478fbe1f143ed865313ea2b0a622c0db0889310e23388ca988312ac48f4c3f9442018c195854c987b08d411c8194987706ec2ba4c3983de30042d84c37980216ba61ac08307f216dc3fc81f0986715fc2b54c31807e00ec22a4c2f83021412616c3fd06b12b1e28a8ac6984f309c615c9310b76249a614c16f0259309e4988c1d124d2bd657a889e984b2cec611c5bb0a6d30864988927183f0a8c5614c1d8a1e14da5a1c2d50d0913ae49388d9168624b2273c4eb0102139a60dc07d00f213ba60cc6130c2e16ba60bc52d0c71305660a846708d622da60ac8c308d2241a609c3270709216e433885a982305cc0774a8b8a5215aa024c091009121fe23588bc90f712ac48b487781b622ea439c86f097210a2437c42f029210a241cca23096a20e2435c20d0b61219e22e846b1171218e22e801c90bf12ac3ca485b9226117c461485791be1174474485390822914339484f807e00f42ba484d83661e142ad8439887209e2420c1a1135520e624984b70ff2018a41ac47b1053160433648218342098a40cc2bf05e520461d68312900b11ec2c3866c8ff316bc10785b68fe7094c15f81b304ea1fc650c82f28fd3067c4d247e18a522a2a00ec83100391f7e42287e08fbb21243ef47db90821f723ecc82d0fb51f5e41287d88fab20743eb47cd907a1f523e2c8390f991e8e41087c48f3320a43d14795906a1e623c9c8190f291d2e40b8792807300a401c402f902600ba042c01f0e9501260148048808f00a40234045811200c40224015802a0212009c013010900460088084803b219c00e47e190f600723efc87f00391f7643b801c8fb7218c00e47d990b600723ebc85300391f56439801c8f9b21bc00e47c590ae00723d1c85f00391e66435801c8f2b213c00e4793909a007203dc07b003901e603c801c807f00fc00e403d807a007201cc039003900be017801c8e97204400e407d80fa007201dc03b0039014e3a5805280131d2c00440718f3201c23b9c7990ee51ad63e686b48d671f3435947278f9a1c9a363c7cd0d8d1b4e3f086d28d631f8435847058fc21c12374c7e10dd11b963f086e4883f1fcc20f478f8fe6))) (q (q (ReplayFast.packedGroup 6 0x255c27a874d05e932a64f98738948b291459e4c6d948a0992000c2a90006093467c84c1099a0b1467d8ca900021fec3fa872f0e860994636828c99f7130400088010d820e4267cc2c500d604c43424cf78bca0cdc5868a5299eb0ca42174cf3882e10f2677cb3d165a1402414c4ab167912062408828906b18f441a40f381e60a943574ceb88f63342674cbb115c2127a635cc6b0935000e353800299cf17242a34cd38dca02f265cc92f0a1e249264ec2a11819325e4ac864c992b010c1b64c6b82de128a1dcc5070772140a570c14101620342554c24d054230341468a598e8a1d3a19fc04306de0cfc1b842a785aa06cc3268959189d096e1df86ae81e709341538aa88147074c2d84003800623ac05188e1095603cc505880681e72b8447040a3800623ac24280f31012201c39d89f30e8a282c12982d5014607fe155867303fe0a2a051c2d5096612c4444882315421be4129827701462962079c00311d6096c0798b43094e12ec26384f509e613c446f863f08e228346468bb1089e19ac21480d3016e0cbc07f831506e622cc46e80f7192a0d9a079c0f3116631a64ff88010d82271253bc5c50fd1291e1298c6a938b0b141c840f385aa2d0c4a88a7701e6237c4f982d684b7000c12d8809142a1934474425b800623a447589c504b62d0a4f4c0c702950a3e1dd896284b7231c235864f0fd627f43f2874513e612144448859104612ec26684cb098e237c52384b109660b5434189e9128e1bec35782ab0ce607fc145828f04b6045a523c46b146f193c3f28a0b93e627fa4f4c21d0bce089447281cf129a010c46e49c591d22cc445988e913fe2d0c46384bb098e13c446f847304a60b5432787e312ae09dc62780d30366114c32288e481e719d433882ab055a03ca3abc3c108250e461518c0c85af18fc23c825313c9044e4458011002a004c3eb40f3898e237c31f84cb099a16e44448859104603cc4a386af0b8616fc4718a5b11cd03ce2ec85e70bc6239447385270afa16bc3118a7d146e335a001c00305ae23641548c41167a1fd43a1824d057e247c146810f02261ffc36187570ff6285439d872f128a0a941328841032e249c3268933138a0e440798276872322b443e8847118a02f464b86e10dce245435486b5082a0e4424549c598a21b762c18c8c8b27117448a42d780060b5c46782d500d50da628f8a4685af000c1628ca900d620cc434889919ce193448e82d70e56277c4ea880119d21a1216bc06b113221a44198ca91082245c16b88bb19d61a1440389f300010b5e03582d70fea275451f8c9712150b5e035889910d220cc6548ce905ad055e35789c480d712ac2608b3d0e5a1a12001c00311b222b44238485049a0aa415f8ca900d61cac4ef89570e862004146828b167a19cc0ff84b10d6a1bfc13b80a382ae028c08b406b8d7624cc654824d0552099403587fb0fea200439d87430d820a34606809d017a1b8437c827702ae045a035c2a9049a099405b8ca9115a21f44238b3d0ce6129c2588bb1085a10c448a845908fe11ec18a88c5121202e40218ccf082e0cc41b482a50da21c7c4a28197049a0a341458ccb00d6056c2c9895e8d770aa465089270dba277c40087ef167a193c25386ba8dbb0aa46508927049a099405b89e9167a1fec50a86dd0c9d27a6154824d04ca02dc1528ca1124e32a44568847094e12c464e842d08621b343a3845906521b94146864f1212332c04e87ed02ae053c05e8a25008603ea4e2c94712d7101c19a836e8e3b05740a980fa8dfb0584262894686d31d1c3b48a6706d213cc21e4303849a0aa4650892706061fec3978a1504ca193c05b86dd88b2119c634842e86070aa46508927167a2fdc33984a709620c0c4ef87ef0c9e1aee22c846719a22422181c2a91942249c1268c9d0e8e22b443e8847128a0a9413281970d9a1b4405b86e50e3e10b42188459062a0ca432789090fca1fac3b586bb017a333c021836d06060c043c246bb813a02841488785043e164a110c6dd04c9000e24282c5000608822cac0130f45088640f8885049a0aa465482210d0a2024403872f13e61d144a28265167a0a3414581fd0316027425886cd0da21ad4382871f0dfe069c08b8ac300d60772110cca910aa221412682a9099a132c11087fb0fea1cbc3a189d504ca0a341458683013a282a110c4c7119a132c26684bb1952215440f8885049a0aa459e8673094e12c427884f30442193c46b863f08e22ec46468429089e02dc18a832f06e6099446587310ed60d9a110c24d0fca1f8c515874513aa25141458683041232e2036c0130fbd000e242824d055232a466980010ff61fd4397874313aa1e5c4a282a504ca2104146828b147e1a0c3428197013a088426681170dfa1bfc372871d017a07742ed85950eee1b4c0018ceb112a2274450857919190006654824d05522cf433984a70962271400086851012201c40686f10e5e1d14361879704ca0a3405b809d085a116462f86af0d9a332c3bd86e500da055c0a78cef0179000659e84a70c92093415484c70d76000444a863f08e22ec44f280b712d51aee35d89e90f2d000626682a90ce6271459e84b11952093467486b5000200cc37f8277022e33c639c8745051932a612682a91951334e242824d0552334c3fd87f50e5e28543a189d50f2e25141528265051a) (ReplayFast.packedGroup 6 0x2024407872f0e761b0413182751ae3070c6b7c2b305e535ae12582c901be09da6b4c64f14260bd2552c2bf1549359e21a824b001e003400580d301de05ac13b8171057e2fae14c879882cb059407747e796ba2a62147c00f001a002c6b387df08d619443f786c10fda1b0c3f28a2b13e6060412582b317d6098c6068aaf058e0b243f3818108d6205c409801f146619ec28483dd051d359e6b482c9058e0acc5da8d6708b211ec418882d1ad61fec3f38a989adb131466d4d6b81b6092c40b8813003e1cbc39d8a671a1a098c13c833103121ab437e8947066a31126b4c2b30302092c17a87511ace1cec4b988309acf11c45da4d658e6e09e26b1cc6d0ce535860de85749abf178436a42dd85ba09dc0af86849abb0ef43384ab98c9e2ae422143e5821a0a621ccc3e505fb0bf41cc4d5b8e8209e2664c4c91991356622b846f06a5355e270849a9aab11cc0754cb1857a12ec3514bed858632c216cc2d917d9354e17b813505e511de23b84529aa30aa43fb4bf185b62fc43414d4f83da16c23f3c4a70fcd353616582749a9717b46614aef83422bbc3264d4982ea05bc14d4d4781a605dc0804d458ad615c42fc81bc96af14340d98c4f0e721cf451489fd0ed625ec29b81cf06e215642dc823f080a2d5a6a1c08106a535062ad80d9190934fe3ad87f49a7b0fe42514d3b82d2060a574c1a315d134e62e885cf00c534de0d9851704f203743584d3580be01742eb4b8788862e1c2ad42f18366036c19c8043178a1e343c889fd0dee1d040e780fb05e209ea699c5890719252619d833d129118d63a086349a63048c2514d2f8b9215221acc30706b134b606d88c49a57083c14e4d2984960acc57d4d278a1633a66748536972f0b2c1258b97129d349615b817d05f1348e13b8d0f05921b52690c7a90e5e14e468fc63104c532662938c989a3b0ae42e286729a37144c12787849a2f00dc68b4d198c7e11c42274d178d5e344268ac16b01d5344e294852b0fb534461f3816182c2251a687c277044609e2198c4170662110a686c0b904a20992685c2b30e5e1ea41348263017602e4318824f0a7214ec2e185c5062e2572680c013002a00ea67dc5ed0ad933be22a83fd132133a618a842896b70cac5ad4ccb862a33ea657c0af01a107f60c581fd03b9323e3a388090516163c3414c218e922002596c373137f0c1c01649358c7a26fa40cccbd0342227224ec5150f090b5e029877c838f0ca40abc57b14f5000e143815711d6231c00182c5038e12ec26084cd0996131c47088df1032127416b89fe893b18fc253847117622834214844f015e33a407380cb01fe04b44ef849d07ee264240cc63f058a222442c881908ea1a0c227834911ca176c2f388e7128e24d416bc80113e61b044e282d7116524d64448823050e27fc15684a70962126c24f86af074a07ec49a8bb0838f0b1415188c70d0a2024403880f0e761da44f986c113fe129c40c88dd138a22cc23f8429062a071a55bc45b06722aa62ab862f0879277e31e857d0cd9071e17a82f3189e13fc27e81c706e1206640389f313fe12c425382a30ce60ab440786c110122c0c39d87a9058a2224411858919d611ec47184291586171418a88e70d5e277c40c88e50a1a271c55b8558903316242f6881893bf0b1444488590bb2206447285e50bce32bc4a348198c7a149c2b681a9189d0cfe234833e855b12cc15686748f8f1e7c5e38c8115411cd610486728a37060417b44f786120dae1e1802c86d32b8421843038af60da20abc00102ad0716596850482af2364181893302ae249c0d088410e62277c51587ab10021d3c59e8c21038a23140e4c2bf07210716253847f08520c544e38aeb1259055e46c830312660aa40e287310e66277c515876b144a20043a78b3d17ee19cc2538ceb1212055c22d84591a0211a448a8429118a18fc19280c3130e1f720abc4a70b72055c462847f0d7610a406183250fba14946374157894e33ac48484b105522364456887d108e010c0e48a8507222ad416082c30486055a0e4c4a719d6242435d80b703022a1a0e2c2a9049a099405b89ab11b20c0c499836b1212146c25d81c908b213dc278845b085e2cf448a83150ff618fc506873b0ed2071422741c98a36236418189330552093413280b706d62424456887d108e072423f8a85118a12f426484c517d6060439a84b108122cf459685088e6b03cc665894705822aa20e4c9ab0552093413280b706d6242446c86bb085e2cf418a87fb10021da4360881903920dc427d87348a3723644d582a9049a099405b851b08b21aec59e87fb10021cec3608819057e323a28dc8d9060624cc154824d04ca02dc1b58909054a14cc456887d108e33bc23f8a85118a2fac05c81811a1212c43688ccf0f8e105c198843d12be1e2428d89f30b8e19ca684cce5167933be05b82a911b222b443e88470d762cf467787ff1002102420386c30d8233f428188191a0f1abc0bd8241128d341636185048d77129c216436b88f633d2181c30316622cf2181c4ab06061aea0e2c32f01a60dac0e282789a07060405e4d0188b22ec421989150652116c4844cff866233ca67ec17f0276140a67dc0b7086133e623784288e9b026c070413188e610b2035c72f04c9000600082a90006093416a806b02621a1451f84bb119a283406982771742)) (q (ReplayFast.packedGroup 6 0x1e4a5bec7ab161b1fac326468d8a8218b604b80950c4e1a343164abb8f162e1444f8abb19d6224a55dcb7d15762e1444f851f0a42160c45388a30a16025c04a83391b5a18ac35288af0bb62c3456b4dad970a227c28f88a3067214842c18dad0a8616e429285230f261e2c285807500e601dc2ec8db50226253c6dbc7fb1606155a6dac0c9086136b604b809500ea01dc313862d0d4a18325c2cb7d0f16142c03a807300ee01642998dad114611c423d8b85112e224c05b8af5067214bc29687930192044c44381a1135136c64bd880b15ad36b62998b7d0a4e2bd25c2c47b1b4e10c25bec78b085236b404b809500ea01dc3528b7d113e147c29085410a8636da5becdad0d4a22bc3c58429061610b402c8533005a16245c2898d16fa36d25c2c0590f1610a41858533005a16246d686a5115e10b404b809500ea015c03b8b851b6236d43c9852f0bae36de30686269b6b01d4039807701860324441811303020acc4a782cb1b6705dc17a4db18c6e025c04a807300ee16e42dd8627114e169c2978793016202bc25184ed08a536be09584a296df2f0c5b74dad8c6e199c3c580590b0616246d38428969b025c04a85b90b762d326d5c7ab0ffa19c26d4c2710de202dc07e4da7861600b26d2ca290f11368e1858d6698b3105462c84ce9b4309540d58d4c8ae718dc2b94d9f862a2b4c29d4d9d844e25226cdc4c71096021c40a864b0fca1f8c3f68a1513e627543618bc70ce22b5c26a8a3f0b8a170c2f38cc912c53666066842c9b2f042c08480c301dd0d661c583590719365625d8a68952b068454a8840975719045d544398c6610e21b5c94106d5364e47d8c7d11ed36460f785b492cb259414b4d41934e1e1c554843d088a1794317841708323502554c9a70f0e2aa26c7c27f008d363623884289923106c648403d8c8a0d244d98cc30ae62a2c072852b00792b2e2e18aca9b1732042808503080e04d44b144f989f219d46c4c4f509e235a227cc7fb10022854360864f09f20bd26c3c683141e0a3c10e89468a7b009c012853c8f93014c3e485c69a7b34f424f4d859106004c00a80110fa9360e12582749b0335fc13a82770366036c45f4d7f921e31cc4774d01862a10c423581810c9e1fb451280b7176933ce17d8cf28017002c6804d39801634e2655c00b195530fe0058c3e9873002c61c407b801601ea60dc00b183530de0058c369073002c41c4079801601e201dc00b007501f6005807c807b002c01e4c31801630c201fc00b007d213e005884e9443002c5104c01801630024cec00b1339018e00580628537050c14d4d7993e61e143388bf705fe12c45f04d6787a200b26a3c47d01a131fe23e810297830f0c1d743dd84962f04326416187ba0582630c5270c8215d25f5c0cf04e119ee159867a97bf110c1f3844092bb26943f4895c833f067c4aec19912b92ed606d80f6948b29144d546038a4e180c6a74bab8bfe1a724d0c415097a10f2424c35308ad20960218824908b0a841268afa90630aec05d826889ab1354529482d862e144429d482586660db2267c4cf0d09207620a84bd0881205e24d8813880216ba363c60509be1a8a147c15302aa1a1210cc6a30c261a7a0c6c67302ef27cc3a7402b844600aa02dc18d0312098a015c21905e500a628483dd0815007e04d895c801b17245af400b8016209401582708017002c42482cb001a007c014880f0d8205da014cd791062002c5378848803f35e4418800b10921cec007c80914dd00366bc8831051e20740068a5508fe2112006c00b109235e44188bab0fc5002e005828f103a11fc5da400b8016003c00686c70f3235e4418828f103a016c01580290fbe117432787e30fde255c360801f02ee0af44098beb0205204e005800f001a1f7c6bc883108ba193c3f189571acd05de147881d0496016c015802904ee034c0bb81028e1706bc13a42af855e31fa362c2df052d01461578263008b0804179401f9af220c4007800d00161f7c22e864f0fc6255c6b58787051e20741258817102611f44168bdf058e007c02280050832037413c84410886131419c870b0db1011622e864f0fde1b043f686c30fd61dac3f28a2b102e204c02886c5008a251a028c81710261b8c6308d6d13420142630c17f05de3182028c6e300a202f441ec2b304c9014602882b1048a0be200fc00b001e00345ef82c71af220c43ef845d0c9e1f8c4ab8d6b0fda1b0c3c3828f103a097440b8813005600a4141801f0dfa251c19a8d6d1a8e111200fc25d05062f7c15e8d7f0016003c0068bdf057a35e441887df08ba193c3f1878712ae092c409801f04f20cc40d981ab107a1ab43208419088212ec2fa86a29aff002c007800d0d8e1e64147881d00b600ac01480d302022fae0c1816305312f7e6bc8831001e003400587df08ba193c3f786c10fc6255c147881d0496097402d802b005209dc0698283020205de0bb818302ce058c5f546c79af220c4147881d0496205c409800f001a002c15f82a1176a116423f847d0fbe20b43278d690fca1fac3f187ef02fe05ec515876b12ae1b044a28265189e09dc179809b03862f7c05e86e10dce1b543638045808a25aa5f5c00f001a002c5528bea9afb11cc2174d7b87ce155a6bcc28f103a11cc5da470b8e1606e26bbc23b05d535d60f682df053d35ce15982cb0496) (q (ReplayFast.packedGroup 6 0x144e28981890a712a0632085f51501336e2f3868304461e4a5d4cb03175131c623f89de96df081410582f8968f0efc1dd8508967f080c122488b8996336a3c9c50d0ab1195e52786828cab12ac5d64093859614340d98bc30ab1015e44382cb0cfa025c04a807500e601dc02b86570b76229c3c986270c521a9c32f878b0afa195433085891146224c28681b3111617942f380931012367c5378a691136225c25d849b1b36113a049c2cb1096024c0488087102a1cec5818d4d04f6156c12a825701a60ccc08486b11106035c36c488b8afa2dbc451465780ae0b2c03a867d00e60bac32b88a70a1e222c341880713e61efc33985990546074c14b888e911719f404b80950bb2176c3138629114615f43534657910e015c165867d0a7e025c04a87930c4e18a45d386a680af221c16585331096021c02b881500b216e42eb8657115619343f287e30fde27cc4ea86c10ce219cc5f78a69141e04f425884f5056a31c417b4657910e16e43da888b05961e4c039807500ee36ac44d867d05d614cc29f8097012a01643c586570c5616245a3802d0c72196421447b58342092c1598b3f129d195e039807500ee16e46d5889b0cfa195c3da86730fea36e64ea8a6f112e18fc55d47b585462f4444747938bb217b434188a3101214340d987b48caf14fc5a387930cae18e25a3c78b0a7e0eb424d8b471b5b18fc31c479384da1e4a6d5c4ab136a367a02ac07300aa36ac00b81ef025936ae03a80570f2604ac0f84d9f898229a26cdc30d06a53566263845f12e62bfc6224d27826e0bd25fec0b704ca03344454bd985662e36125826496f3190c44b4b2b867235043b24ae585b61a0a502c78713aa2812569c12b093d2aee29f8638946f0a8c3394a23856a0bca3dbc2cb12e51b261d6849a8c5b0c3c1a945a1840a0bca29fc53f0b42154428f86c88b4314fc5bc8abb1156168451184a700ee0164451862d113e148429185250f261ec451b888e8c5b2aec455853f0b421edc2538d9b0c9622bc3f289f30c5a19c235fc12b053918b629f84a7171a2d322d0c45d0f6d14fe55d88ab0c6e14fc35f862d08ba168444b8cd1129a113c44f88a3065e2b945df462d957622ac4e786bf085214fc316889f06160c54595850b00ea01cc03b853b0a6e16ec453852f0f26032456981128c5b10a41858abb115618dc03b851f19a20d4c227864b112e1fac4bd862c965710b435fc07300ea01dc29f80590d7e148429183b10936226c5958897082a2aec455851f114614943c988a708b2193c3f287eb093a25ec316843101922e1612581128c5b147c451850b0652224c19c85570bb218b2595c07300ea01dc29f80590d7e148429183b10936226c55d88ab0a3e14943c9805703e6116431b864f0fca27cc23783530956115c05780b3053a223c1388b3d02252b6615482648d7f01dc03a807315b2044c35f852f16562aec45584590c961f9429687930a7e10c405880af093e226c5ec8b85112d2f6629685270c6e35625c2c50b082a092c3c24b2b913e2aec45584590c961f94514850b1b3d2b6644f8abb1156116435f864b0fc627543f28a290a5a14bc3c9850b012e025402c80c908620c546d3853706fa11bc2dc88970c4e17642f78ad895eb06b4358498d945627cc15d8bfd04d11afe44f8459157622ac28588a70d7e16ec578462d812e025402c8da70a82150c31345a191262aec455805908da220c214842d01860c2c6d385250f2514fe29f88af15762cdc455453f80ae016431685b9131a228c29f889315ea227c2eb852f0a5a16843c98b2b170a36ac33887fb0f52349a5c2c07300ee13a425180b108592cae316805900ae2634451853f11262bd42eb852d0a5e1e4c55d88ab113e16e425d850b08b2192c3f287e3145227cc3c385370ce20c546d5889719e62e1257ac0970122148c2c28543070e0e342248c2c931b015c02c85270a3e175a29fcaf50c5a26342dc8097012a14fc31585d9157622ac25d84670c961f943f587e313e625ec3c38671156e36ac44b4af58c5a16e455d88ab00ea015c34884670c961f944f9898d0ce60a8c5ec888e931b2aec45584670c961f944f9835b0c5a16e402b80590bae369c297852d0ce21e4c6d5883d88521a3621880c3090518b655d88ab0c5a2bd43468467107a1a444c688a30a4e147c453889f153f16ec54f498d957622ac233835b0aa2192c3f289f313fe223c55d807500ae2f642c5483d957622ac04b809500ea015c31485ef0d32229c32587e513e619c42dd889f17b227fc447468d95ea1a3425d8dab085210c455d88ab112e118432587e30f0e1f9451580b706b601d40398077090603340618113131a228c54d863310792bd6346862d157622ac03a807300ee224c2c2857f113e228c4438b2b1b56225c214843108fa116457a88830c9614bc29687e50f2628a40648113034234044e34b2b957622ac3468893097610a423e8b2a85af0b5c2054dab80ea01cc03b84db0956226a5c2c3bd06b6021c03a8073102a01dc259831d086203243b081131a3a014a346c68d00e601d403b84db113612ac18583150c6e01643168541113e00b423783730afe10b422a80af0f2614bc45385bb1b563092346c30b062a2aec455850b00b2225c346889f005a18b41be8887085a117432587e5145214dc29d85bb0342229c445852f0192) (ReplayFast.packedGroup 6 0x267602a899c865b0154196406380aa018a4adc1b312b619324d2c1a3134a082c1314df580aa015c0088015002600fc2b74df380aa12dc25a80629be3105425e8a9a95f3143c57c4def8a4614943ef406d80aa00540364baf80aa137c2708bae9bdb269c4ab8ac11bd718c413c4de98c6e28726f3c9c502ee28da6f2c5290a561e8a2cac055002a16526f1c4a5139a126c6f0c1431671377e2298ddd815e03aa601c2df052e08d4351475d82ea300a18fc31f0eba141a6edc337080e0dba6ecc45b1535375e3438b050f25375625a84a29ba701540098011002a1e626dec5af1b7a16ca6e8c6370d2a16ba6e7c2bf16c5372e02a85ef186e16cc34e8dbd8a5e36e611981f09b470fdc18683ae8753006c1d481f29b3b182c3514b3982d62ce26c8c1751b21366e2bb856c9b2305b424f4d6d82460a7269bc345089d3456040808305d5344e2ed88e68e131c2438041a5836606d40d24d118bf61a6a074c0e900f1011e02a80469a030fbc3ab4cbf900e2542655c2d504a609f2645c6710e5a29a2642c20d049102a6054811498cb25443968a36966b2cd45d64c6195421c640ed4c3b946e30d63968b42984b176c0494c238a1e308a5fec3390b76298a5cfc25311b52e761e283b096c334fc3384b5b91e606844644b4d82e20b8a5a4c4a50936050c0964b39816604b257bc8b30392236a005c0550022002a574c50d0a6d2b9e0f4829695b707b414b4acf89c6181434d42398472015e02a805685e3118c178400184ba000255dc58d184916f62de8ae88ae701540a080628adf15cc2b7419f804a067a4a4c03712912a0e12e8002800319f40004a4f806a321251dc83b191528d622d8d6c92d7174c5ad48af88b625aa455c4011869229e28a8ada8fc319143f048a38c8628ea44fc5db0d0505860478160890318f424048978a5630ea449c52f1b21223e2ff8c60910f148c5674815846232fa37ac3f71b35150e2a18da28d7302cc68a453f8a4e344a28cc0550026004400a87cc812f2a0c04ac05500220054009884e80ef030c05a407380aa28d202bc0131955015602a889300ae227c2c280551126015c039889e80eb0b5462740738a7e287202ac057113e14fc37a805518de22aa02cc2b3164d015602a88970a32119c32987e313aa192437a8097012a22bc3538b9e80ab192437a8097012a015445786a70c5217645278ad680ab119c37a8057113e025c04a864d0fd61f8c4bd878716c2189c2bb88a3067201cc02c80550ab501ce32687eb12f6015c44f80950dea025c5b08627110e15dc0d988a280ab015c44f80950dea025c31385771146205429f807500e601dc31785151536229c25d84bd128216c402a889a80b3129c02c86f5012e025432687e50fd627cc4bd89ff111e1ae43148b9d0bb22bda559c17b1565287e1478d8a9383130425585009107094405e48158dea015c40a889e9097005c06848158a7e153237ac5b900b114663218aba870b0aa46b141cb8996294a048c2a90ce5021e1658d8280b3221c4258087102a1bd44558059114606cc32687e50fd61f8c4f989fd12f6255c55d80910ab6157433986710c6214640e584b1096609e413a86af0d9a057469b8385112e190c45740918c9a1f8c3c3895713aa1fac4bd89fd0fca27cc0d9884b010e205404888970c8622bc3388bef0ce612c425981cb0d5e0e14340868305b634421c2c84b010e179c2f289468397081c10181ca81230cbc02b889f1096025c0488087102a10e419c889306520e1423e8883181e036c264827904f618c412a82571b3a15623c5cc650ff501666de86f5115619343f289f30ce201cc03a80770956226c25388ab0c9a1f8c4ea8057113e15dc3c58057113e287c2bb807700b22b5c3408897097619143f08ae68f1719f404b80950bb21a9c31546f5910e14fc5a686f5132e228a37ac4710dea225a3b2cd5b0f751bd602b889f0b06270444983390dea220c021878b012e02540c08765115e1a9431585d91692155c3dc8a2516711d960c0833908d2010c4258087102a131c6a086ed0eca03f4665836c96ab15e431e866c969b015c44f85830dea1e6c457888700ae227c4e088931106010c0c08b391b721bb259cc057113e270444984690f1603f407d80b701b62ec444b46f58f1601d40398077167211fc089894f05661fec397842d04962ff202bc07500e601dc5aa88830dea015c59c8d0080af2d3437a80570d4a22ba37ac6f51b95373623e842c9b9701d4039807702260acc45588871b9306841ee4dbf83de16c237acb550de9340608987b5110d2de63fd867295a30afc5684b4d80ae2d344574b5596aa1eac3f58057115e33b4455863b15752d566df88a30a1a015c4578b551b921a94455846b0c961fbc3608b790392223a5bcc057115e2d546df88a30a1a372435288ab08d614fc4e886b90c7234045bc4dc980ae22bc5a6853896ab03c402b88af03022aec321863b112e22ac42d80db0c961fb451280f7016e2d5455d80f100ae22bc321863b10b636fc45188ab0c961f944f988970a1a372433d8537094e34026e4c057115e2d3435288ab08d6192c3f786c10fca27cc2e185c50302021c40a81a105662fdc6e24dc785ea0be410d82449b8b0bd417c86af04361c8c1224dc38c7618e26e0c24b04f136fe02b8dbd915e190455d405580aa127a6ddc2b50ce5))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae42d8850b0b1201b412d8eb29d7300fc01d84510fba01ec03e82bd0bb21624036868310123a8650a8ea09d6b3a0c1b5820503ce126c75a86370b4e096c34d4eb59d6a16c275bc5b3052a128a6dcc23b128201ea1b5c36b1b223a0c2a08e711b720ba253fc01114fd36e66c88e8306d61504330896d1ce2127c605812d00ba36e42d882e91d6b1a5431c4c0b981600421b5cd9106d60b8a759c0150022218c4e8864b0fde1b04314823f0f4606840898d990a361f52753c49b093e13dc73f8e9086d71984741823b1d2625041b583a500f60df4216822d04663a9a749c23b189a36f2741c6611d263a0c2a082bd064a0ca47118eaf02561f6431c86970b0629fe3ee84bb0fbe29fc3424eb1960a227a757cad31d5b3a7c24d4eab80220fe46d741b980b606e264ac90511aa24a44888c951181385e1268e169b2723d46c988c89aff35fc4664e839d060b92754c8f911d209341464ea7818e3a2264ac33919293a96499892f120e244c495889f06723a8e58288a68043008440d4e839d2615044b68e828b2712ec18a85929d273a4c3308e2302563a7c09182951b220c5475182eb045a01ec1918e889d47126c16f895309b61a5c00a87db0f8a143c2dd85370f561fac31c85311d4215f45d74ea190c6192a2c9c59318360c847344e9f95ba0c2403e4b5b96b6236a250ce9d0941344e68988e49d3b39fc2164e9b924e24544848c2b125a396619c8a628b27164c34288090f5228543258e589d273a4c1724e9986e63a5274bc8f3124e22f463ccc7916853a5618383509d27388c0b68e7f1d06137c34c86911d1a380400a8011025a017c0168e9186fa10b2746c37b0792104a741ce2302da126c56e808305c53a0630f82129cdb39b46138685101228543268e589cff02c47354e7d8ffa28da69ec3c90c51198669e8d9100263a0473e8e7f0cc139f62928e7c8cc33a0469e8d9100260b7c56e849b097608b411d82bd062a3a0c72086611d193a3e15988e29d1b3a2c3428e7710121ea472f4e8b924e23ac46c892d185634a2330c01b0cc23a1e2c48629079200b2330c66104d53a0e7408d3d15ba126c25d8d9100260b7c15e83151d063a1c72b4e898426018a743c64d1cda1f8c5018c269d073a0469e8d91002614ac73e4e819a7a3644009823300e63a042928194889311241a84e819cfe01fc740837d1d053a1623588c49d07005c7118e6b08593a0603f801b002e00b402f812d1c4531e663c89c49cff14bc7384e7d846e39ee0f481949cf30b7c17080129ca7394c3264e7791a224844918e75913e2c1463e4e7392b622c2738c23b046616c2737c8d9125a256c4994e579cae24ca736c7a50f5627543f586850c9a24ca176c08305d939ae0a0812c9cd324e4483845b12252b3648a892d159a242269ecd3d1ccf020c04082e2940309345004e658a2a15626cbc8f511ca327445f4d3d810634f414a8d970a4a15dc71e4d978036365c2c4802d0786254c68a4e63921223644988927122a24b44628339157606cc06d8ded0f4939863d48b031cba397e71d8e5a9cbb248c486892112020ce44534e5b8a762aec47381a111a936964848915125a0ce4613845b1b4a111272cc92f184624926cbcd971a29395e49789251256227c5048aba8b2724cc2c98e558c96394e4c28c2699bb33744974e519246176c4904d979a7a048c040801b09be254c1ce83f7005a0df41bf8b69030610b45908d971c9f09ac5704e4d8492392e35386289c9324cc46c892718562bbc4754e4783663812722c4c71219390e263890e9c8314ac4cb4e3f852a38f60e081949c772cec4918515124138e626389129c6f24dc49245938b2624ca71ac24b12b538ce39c87e50c96230c40189129473190451c4e31802200544ad89730f9a19146af4e2f85d60a6261bc063074a30da0b5c16b016603ba716c1a1039938ae3c989d30c9938a616882d3128d389e28f845508a60ff43164e258362177c2ac4d6f802635ba711cd3d15ba128a4c1c431085202dc22c898304c9388631482291909387e2ff86a29c3b11cc6cc4e1b819a35f270cc0e508ad00f62bf803c9c2f0aa40488e1598420a32709c6f9022934de2378d369c2306041598dc69c1f10bc43780d09c1b0eb42d74e0b85660bd2700c22d0c51361e1c7848a9adf004400a87dc83a3011412181d0842318ac31182110491357e00a8011002600722b1cdf5012a158c22b4cbb93fe0a342538cba94230a8c1c88e010e9d1c264808ac3120903e60218653144e03e22a9c0431422194a28bc5e31abd096e30f86170425081624f849b02460e9403141b9856600ac179826300a2070c0dc8709034d007e16585530a2e007a09bc2b30ea21fec4048d6f05ea253c54c82051b0e04dc12d4e09830235a2703c47b0b121e6a00fc2b304961a0c4048807101e1cbc39d89f30d8209d413b8a99129e0144132805b02760efc00f4e058bb62e045634e0393e628da700c9f3139537fe598867483d707ac0094dfd84d62c841384b518a1e2b0c2dd8b50952f1a0c5078a968b43082c2d04045840e01126fdc1e3052d37e62f885f3002137de6fb852d0a5e1e8a6fbc5af0b6a08d42f885949b1f030c6e6405580aa363a69cc0551a7130fe02a8c3e9873015461c4c3780aa30da009c0550025004602a8010802b015400a4a2180aa2882600c0551801) (ReplayFast.packedGroup 6 0xa8c6504ac5973e19343f287e31452255c56288f316b6271c47a4e499c920dec1be836b0bde3a0431b85af0b620e942168ec91d9b1a247104ec9893e3a9c2b980b11d0b32cc03c4e8185ca0dac10c84e10bde1a747248bbd06fa18e42978e57064e10b40318e7f1d0216b42514e6d9cfe09c272bc42d019e031c5cf87cd0f461e643ef8e55857e256a724c2e506d62ef42c54293857e0a4a5cfc24b173d2ef62bf8527175613dc60c4af39222395c51f4a0982de39fa1fac4390ab509b613688f9124a24bc2dd8b4314123072136ce6d0c9a1f94514826c86d72ef425d836b062a2bcc1be857f1c7639541fa8ecb094e3922579c4f7005a017c6ea8c29016209c45794e499b32392272ac3f512663a1472a43f587ea19343f287e3145227541368684984f09b43d587eb0c960b5447c4af395e6000c47c89bd88ce23b2136c2d51d9105964848933184e1eac23389bc8217042c1368165020d3b2e4938931184e250c5d64e559caa24ca764c8f3184623da763c12d002e07e412d4ec5858a23ca5dec36b1d8615fc18a8565094e0ba43fd87f50f522c0c50a89d5184e364c5de8e5112a13b0e27b802d079e126a760c42504e13a762168b21964209aa72bc2c511ed0fd647c82d51cad0dae1fa837d06e62cf4172836a9813137c27089ce926f0044096436b86d630242708315126e3a747114c09862a159449bc4a705d21fec3d48a15177a249449b864a977b2aec53fc64d125d159624d8ea701022b720c8c5310326004c0c885fd0d3a187c11e43f585ca162c1b5c57f0c8217d427b802d0d3a1a8c02f80611baa187c27084df025a005c00881f7047a159431c42e99d0619d45d68bbc85cb0b94174836b061629fc6a1830706120fd41758ba718110fd616f8e311d76263c1fa801486d70ba41b583cf1cdd3ade24b829c9cdf160c75b42e985d20c947374a7f86160c242da8e7112820a54252817514fd3afe322844e9d770b7c26f80149cdf0ba4185830905ca0dac6f98e3305ca0ba418483070642350c73786a718120baa737c2df1c62005430e83f31472162a719c1e70b6938c616f82e1002a137c2fd84029b23131c4884d4382ea364215dc64d0fca1f8c4f989d50d061a1450786710cea344c15d8e09099a350a704c9291c6a23526a1c89f0b7e191e2f18a3a8c4323ac1258e6e85d30dac32385770652150417484210d4e302433086211a860baa604c0831d1a3802323c36b079e00b42bf837b165a0ba4213842105ca1a9c70086210c8e0bac0b8812902ea364431c86958a5e3aea310c2eb02e205d4228437f89b62cf41968b6485d30b941b5842105c20dfc2a08329009212dc0c1842704e20a0c0858b67182a37cc25382bd05d223a45ba8e3285d30b9432687e312ae0b7c2bb81c10a8218e434a86971d1a18841f782e904251a5617082df057a18e434586951c42065414e812b00fa1e8c3eb824b1c621f521bfc36b05ca12dc17081831be6109c21083cf094e0c54596802d06fe2cf417082df057a09c460447d389be18143e94c098afe0a0c085885b169a079c60485ef0b660eac6e1c011022614642ca8e350fbd30862f785b0969b2d3448988e91186036c5d04b4d8c961f945148e5f1242234471a88e2967b136c5b442e9852a1292172c2e905c927de56b88ee8cc3191c31c42e98cc215046e182e892db0a8c6108b3c911f23e459e88e885d30dac44786610652109c210896d05d219842a08e7106d6129c15e804913ee0a0c5a6810692db1c341b5488f8cc215045b342ed80320eb444742e99c1205d4330854112da0ba46d682ec85d325b4704817505da25b470484d91d1a05d4174496d8cc238242a0896c9d7b23bc06d88b4847708ec34d4e0986d637cc6c88eb505c531ce33a8c730ff529fe20080148cc329fc1b5866109263a4c0ba82e28cc319841724c0983ca004c2978c089843308414549f790b627dc45a88f911b60acc70449f790b60a8c33a89f713e638cc474466186d629fc330837b0bde25042138df319663af41718b4d02da3aee05a80789ce731cc3a887fb1b2e3aec3268e730fc6255c4b98d7e9d7b17bc119822d1d0218a275dc9ff11f13a0e4ff88f298e71cec50a864d11f2235c639892a8cc30f3c27b802d096e129400c866085db0bb427742e985d21a9c700c23b1c012bce00188f711e623e45ad85bb15e529fe172836b1be60f3c18a8a7f02ea137c7468e831d6a005475bc58900593ad6119822d04253a0e26f84db0d321a440ba8e01139f2ebc00a801300221f6c3e288630b76273c60e4db98a1615d471d4a7f86d629fc00c8309111d29fe6c8836b079e00b453f82e293ef27dc325488f911e12926c8c08102da2b742524a7f86d60dec25b808300fe08ec1168add094a04b453f857f163929fe3458628911f050c330c16d02590dae15e86611d060dac44785411ce20c946c883291b723ad4755807d0fb2160c53f4eb5840a079c2d88eb38c2a084a6dcc96d040a079c2d8869514b5223e4478d911b720baa447cd9106d63ad46dc8eab1d06198418a86910d32136c26f89411d6e3a640398e8d09ee223c1be85190f8a143475985890fbd3ace3e282bd1d6536e61b58e830cc208cc35f8db89d7335cc5344eb59b220dac7418661057a0c543648ad3040a126c03d87c500fa00ec01f81e709ee0df41bd84511d6a)) (q (ReplayFast.packedGroup 6 0x15dc0f8857f1d8613dc63584251b5e3a6474e802d00c239ec2fb8083079239326e4c92f1246239c6e488d49d3b0c543ef87d70f8a1f6c3d1850f03422df429d4e998afe13dc6d783150c82254c2fa84db1d32302444b807a9d0f0c9c7784df79556240a64ac181117d196e0f7829e884b1c3474e84251d3a15f421680c91b3207c474e865b05ca162427b802d1d8637546fb8e87192a306a743c63f09b20d4c35c8454992b3a740f8865b05ca162476184f71bee00b40308c6b09de020c2008ec11d0d2cae4528875120a24a441f88c111aa2cac64a4e77859639da743cba704923a1a6fbc4bb18d610b40648d990c76154c31c850b1d821f643e687d5003a14c42348339188a1e344bd8ac11bed3b060c9829695cf2b9c0094e9d9d823a72778cdfb00c539ee2958013037639ea770cabb12862b0a61ec0131cf630f411586289d8b243c4668c251221394e72989329cf739ec009436b8bde30da100cec51ced07c6100857d04023b841b585891cde13dc02f8061079e3bac23886590936128c6358c2909de005c58e80830be207c2777c00f11dd3bae724842c95e73b8c4fb8af314d2176c72141f183e216ca771c809101e1ea458186c11b263bac55d82d51ced09f6583827c9dc3160c1004df99c92388c56e80811cfd355e4728661118d196e2a0865a884b1094332826e8cb718e432d826a86d70804172836b1aad376e49088d3108223926abc63b0b1239bc352821909ee017c6ea869d09c2137c2fe893686d7080431d8ed884030dac2bb8201094e109c6ab89d2986b30d44ff4d57894e09c4639c64d149f1f944f9864693a723e415182bf18e519860d98bba8c8f19d41518a9911b5154e3218b3d179e0ffc1a942dd85460acc46d42d3800623ea168ca4f0ab508066ab836b062a19842c285771bf2080477683151bf208041698e1d05a2305447a89291206234c45f864b05aa094c3f287eb0fc627cc3a2876b13aa255c15681ff194a254416e8a0f0812191a169c00313a50b4618a8df904020a9c2ed8e1d182a192c3f587e312f627544a88d92840322b4423887d11f624cc49688d91212000c70e84670366094c32588c512b61f943f580430aa60b4c16889f313fa1dac6ed81cf06e2251c156820108121aba6fcc4611cd237e432587eb0fc625ec4ea8d931dc2321c1534461926624c449688d91212245428a846106723b8a776c8f9125e235c49585db18fa2c144a842a791ee0a9c46a4ee39dc61942775c8f7138a2302774c3fd06a53b9e059803a9dc3390c73949d38c9a274c6c94ea5857e23ea744c2c511e938e671c89329bf323e416a8ea495271b4c36c46618cc20dac2a088171aae3a34549466186d6150440b832b1aae3a342bb8c6b0d4e3b7430a8e890cc2127a549ca930d4e3b72549c5d90be637e46e98d6f152601b276ece210b6127de4a889f69d133a1408e85ab1d11205e1d5881690270eac409415985220a2c0ac8116843f243c57688be83bb0a44146821f03b93b1e08e80629aaf0b9476384e106d63b74504807f0a82355c24f83c3024e3a1403c85ab1c793b76270808115ba126a76dc79710453b3619c8aa90fc53b1e76389551d1a0dac2a085ef0b623b8476d8ecd093d3b6e2f785b103d63b6c76e8c3e9dc30dac76cc5410c713b1e1b583290092388c73f842d0a820b9476384db09be120c74686390d121a4c0b586291db23b82772c3391dc71fac4bd8ac09dc330fc12389369db304fc1388ed785060402763c5771c46150424d8add1dae020c0e08ed91d8e30fa76fc339158135fe47782bf1afd3b7663389369db70174090807b03e12c8e591849a9db32b74041805d024207d40ca8e9e9daf2b7434a84df0d413b4e04a8897109d3b46057803a9d9316bc11a85b49ce72d0c47a4e578c0e313270fc26511c5319e30381e10b6128263208e1e8fa71a8c34a849a8acb15947118a0908591a561fd8adc8b4f1594711842d09c239fa1bdc2a9052107ae29781eb0b610dae3e9836b062a395c1e784271be600b41bd857f18ce01fc34a8e73092e169c2d58ed71c7a01e405a826f01c60a12739cac500f2049c252817301692b1629781e50b691a5663386a71d0a18a410685b10d2a09c40698003158a23e2633c6a71ce617cc6fc85f100261f743cc87df18ce0a8c16284f89ce732cc314820d048e16cc1d58e729d0b04740938e8500c5395e3e9836b177a15fc1b9837d1cae3b2463585a7085a3b44330c4dd0cc13b4624f8141167211443304ec986d62ef42bf837d0fa60c9c764842c9caf0dac5de857f1cae17642f98df90be2004c2ca851900da1f140d98e2a9caf0dac5de857f0fa60df41728327085a3a9c72484bb07563b44769852f0b5a395c76781bf00c6091c11e4ec9862a3b2425d8ed11daf000c47c88f316b623d43268ed5930a271a633c5f31bf235bc6e98c6700d93b4e2d88ed103d63b4c0f08ece9da7018c0f880c700f53b4606780c900c632cc3ee879918ce1f7a724c49b1412128a5dec4f70b1617b458047d386d639241e78b2d005a0dec3e985ef1be632cc2138bbd09c2124c6268e7384e23b3a5dec36b079e2cb4016837b0fa60b945de8421167a17bc6f98cb3084e129c18a82190d4218dc60c85b1092e07841388b9f1d9e01e405a80d301c62b1473982bf11f13b3e00885951ba601b40898e818f8a) (ReplayFast.packedGroup 6 0x233448789110366399209cc139154107c654c88e682c707c40b4816305ca18ec10c426d83be0a5a0b1c1f102d2064c1e78583165a346473780190b12012427b8427096e108418a84a504da150459c812d02c60c2a2a0c049025205ac0c1810304e2398c73b8ec5098e2e0a136c1f10b06162427b816903260f3c5968d191b4e39bc6f98427094e250471985d904e209b2191c50d14b909b616986470e5a27da0f8c1f113c20b940c981f1064637ca0f8c193064a0ca4172826d0842154c73481f11be6109c25b8299009205ac09581290306040c6fd85408fab14542ad45418f4600743ec87df0f9a1f540d9864f0672036c6f687e284db15044f0826c95cf119c482426d84da05a40c984211be60b940f88299025637ec212454184da064c6f9842102d20b942a0832503e22e2c252812b025210940f1819503821a9c0418c3c884b00fc01d845084db09b44f0819304da37cc1728323862a07c42128299025637ec76a426d83260b9419281f1052e0c946f981e303ce0a6409587df0f9a00743ed87dd098e320a0b4c26d03260f3c17285830b1239bc6d383231b5a05a2191c6a5064505a60c9826d0b060f3c2c48427096e10847378019009215f424a82e5062a05a414c8c111a760c2e0818ae682d3064c1368583079e16246f98427084201246d38e6f0afa124c25d84a7062a25044b08813183217640f384ef02e605a4081830b122a249c484892d11b223ec75288c508b6010c5ab430b93ee2024406873b14ce2c0c3618d7f0616164e47688cb0cc2240a185c45b156e3254281426d9cba064c2108c9f06420c945de830709760c541858b3d04da0592185cbbd0326397464f83251be60c2c18a859309be302474685fd048e18a4730c6890c71164e19083250b2539760c9849505ca0a625decc9f06420c945de4c9f83260b940f88c27892a0a6211ac1e3053d064e0c98235184d307623f8d98972338ec3d48b030a6e3972579caf3183a239a579cc1d193e2352191c63b15e508d61728193061208d418587af064615f42c18315172211fc238865f0cb22b9c579c4df09c21a742fe801495cf2bcc5734b91846a064c184830b0f5e0c8c2be858309760c542d38ae71c76080453488091dc61ea46cc8e5a8647064c11a830918d63a2c251812306161ebc2be85890b060b9418a832300c6398423f84711722398a730c1930612128c091832300c60c2c11a8c6b1d161ebc2be85890b060b9418a8dad17223982745c4df07860052730ce631b323a2a5c8c67d09de2e9c5c84b839cc22e0a74cc247042539ee1258afa846b08d40c98c278612126a2c9c31502ca006c00c8e69184e164a11ac23503260c2c192832116d6162a729c66f0b76312261fc2bf11e508d618a8193046a0c2418587af064a394c25d826c95cf23ec1518c3e846b064c184830b046a31ac26f8015060e0b942fe8ae70c8215d411889f90612128c09183231b4b096c03142358d4e08d269ec2b31a2508d60c98309094631ac09182e5046a0c8c03142359a7a091c11a82129a7b00545c8cb9117fb083414b4b9187e610043144ae7864a2786190858a846b077c11a8d3d00c5205e4048515160629723d7cc6b102e3b2400a45678c761a7a1e1c63b0d4a2ee20c9cb910ace07c421282e503260ece1e18eae83270c5464d8daf18d6064c26f84db15ce1f6c00e85830b1215f435287c50fb21f3436b85bb067217645314193993631ac25d83150b0616242be8e6f076639ec14b81e90326004c31c83d709b2196421680b717fa234c47289211d8206843d7824b13c12ff66d288e311d6237447388df1a262ff26d2cda51cc23a644048bd311a93696456884710fa24c47658c3f1b4a245474d84b30572037c2ef89629d3338ec73088090d0239442ed81a1120a244419c89a89cf715f46d787db0fba1f3472387a2983730c460d4b9185ca07c45e88567172218ec5edc6a50bde1a725c8c5670b0607c42c484f71b5e109403e807b1d8631ac74c4af589322e422b3c56717b6162c57a81f105ca0a5c14c81e702463bd25edc5411de62bd42b381f105ca161473d81ef17b6065273dc8171cf612ec2f784e109b63bdc0f5801d1cd21f7c3e687a30fb20ce432587eb0fc625ec3c38ac10c5e2a6a77bc4e1025635d47554ed58fbe1f5c3e287cd0f4619340d08ed49de707c457a820503ce0b9414b4e8791a6176c46a4c3f924e3b844984af595ea07c47798c9b0946048c2b38c3f05ca3a1c2c54ef5864e018a779c1f1187e0b941e14ec19cbe248275cc92f1dc2249261fc56703e23abc25d8c9b1b5e1f7c3e687db1d7207c457a8eaf193636bc03d831509b6302257ac54115ea07c417283c31936128c6fd8123187d0f0e6fd83c2987b3a3461e43c38936127c1e1812300c52bd62a0856703e2109475784bb193636bc25187df0fae1f343ed81230b0a1e8c3ec8af51d73320c3ee4af58fbe14543a58085005e12ec26d824b003a218c32783390fd61fb450a895f187e25ec3618bc70832105c0fd855b19022bd43664e9d82520a7a726c57f1779159e72681f105ca2f4472681f10a4e25a417285671cf712ec73d849905313a6625d8eab022635bc75c85949cf736bc2d787df0fba17645c445679c9a07c4293896915a6081401f87df00761f740f3864d0b621f8c2ec856713aa115c56b801c9c9b))) (q (q (ReplayFast.packedGroup 6 0x1586165856096ef034c07d4b5788fa24ea36dc4591276216a004c0090db50dde22b837708a52cf60a184a48b0327cc5d2809085cb033c2c040f981f217243558b5e82ab057c0aa42a785520934145415582aa03ea07cc0f9054e23ec49688d91266094c72a42a781f23bb432687e50fd61f8c50a89f312f627546c982e5054e24a412982d50546323c33942a798fa0a9a355c54502c50b964698c8711a903e607c85c90baa288456b8beb097616e41728ae10c9a29343f286ab11d52b86165893295af048c310cdf3093d0b96310856105c9278629285230a16161456382bd1406137c4f04a0385c20b7c0088a0293c301f40958ad3094a129c37a8ad71cd22b8449588d711d2278454c4ae18ca22ddc3f588e5118e237c4bd8a1f12b52b5e4e68b3d01a6116456b8ba111d12b5e3288b770fc623944638957036609ea563c6370b0a086426f84e118321494291807b00d92a4e5f28a9880db005428c806d0b2a002c3ed87d9007e14544e6864d1dca007250fc24b11ba3b7c4634a03857a0b7c1708a0292a72e2c4a94a038a3201b42ca8e35022527860d987fb0e76360a424c4df1a21205e4ea8a031c86227c6c847b99c12239a38ec93d1bdd16066f9843086830d0418943a1893e126c09183a100c51356253838f093511860948298889710c46a38428863f05942a642bb802201b207cc2bb01f10b462f98d4e857705945af41938dea115a0b4c015001621220aec3ab0be216ba07cc0f90b0a2424498816902ca1184496851511b224cc43e8847115a12ec2998485086a136426e8d6f08ce085432587e50fd61f8c3f689fd0ed625ec4ab86c3190206cc5608e6507d20ccc2ec81931c362314021831f039e101411f8e4a81f305a425d858502ca03e415d82d1097624e40ae88a110e220ec481864b0fca1f8c3f689f313aa1b0c26a86d2857703e40b484bb0b0a0aec168c92b120e24bc48985db1702297a15dc4bb1272192c0ae87e50fc62284438883b125223944f989d50d020aec342415d8c961fac3f1897b13aa1e1c340868514a6176c452883f120a244446a8cff06722f2c1688a9a81f305a425d858502ca136426e80f91c3630540ae8e1b097614cc32587e50fd61f8c3f68a1513e61dac4ea8a250d861a043428c5f044e112c2f085db10e220ec4698903117e2f1c640804309aa1c7418f8431147602dc2e080fd09fe19c2225c4bb18be21d441f890509aa10a4218844b019218e429185250fb503e607c815d9256235c723892e81f3160445088711076234c481892911ca146423382150ca22e243f287e30fda27cc4ea86c30d961a1426a815d085210c423980b701f222fa2c0c5330b02320c57345818c961f943f587e30fda28544f9876b13aa289436186810d0a294c62f82271a26176c43a883f120a23545e38c8109aa10a42188473016e230407c8043150e057418f894709fe1abc15c867489ab1a143408227094e37cc33a850303f6287a0b4c58502ca05a4499890908ce118449688d912621454499864b0fd625ec71287e312ae1f944848485086a2b0419783370666064c49e8580832724b446c81b310fa22b447586210496370424e815d014e2a4a0b4c58502ca05a47348193127a153429185250f9a1f6c2ed84d51bdd1b4e2148431019a120a26ac54d0a4614943ec801d0c9a131c7664193832624ac483892f1226176c40b8ad6832739a432587e50fc627cc4ea8193114221c441d892911ca390c50186810577178c16786ca8327192c3f1878713aa1fac4bd82bb09360e3c0c988a5107e241448888d5147e131c19c84d517962a6c67f82d182ba18bc20c82d08327192c3f287bf0a2a176c2cb85c103250aee32587ed0d861f8c4ea87e513e628542538df30ce207ec0c988a510ea20fc4828911147e131c56b8cc909aa1f1c2f386d48327192c3f189d50fd625ec3f289f30bb6229c563889f0b7e2b5c3408223112a20bc46f8bf71a2d05a62c2816502d224f40c9849b0dea16020c9c2710a9a108c31b819282d3161421a848502d221e4454892b11ae241c49788e90a2a092c0d98c7d1c0a1ecc3dc87bb099613343c2876d0e82370413a80a705b61b6437486d301c20bfc234882482d316140b28bbd1206119c15d849f15a627840b442bb8c9a1f8c4ea8bef0fca27cc4728bf712521fb436184a71be619c465b81fb0b7e2d5c15d49e188e627842a681938326114a0b4c64d0fc627543f289f302ca2b8421884a702d219d25dec64d0fd625ec5de8c4318fa2b9a5dec64b0fc62754604889f177a0af460cc12b0531302647382cb1c112ef63f5897b114e0cbc2c0c5810a992e2e1d3807c97070e9c00a4b5785b628ea4f0c6370a99160631b819308ad158632687e3142a27542b041f385320a7411981f28ac31a0c6898561113e2284438883b026d15864528875107e04da172c92b11ae24bc4748d73113d05a616581688327148c292803a82d334f4341416583260f3c0b181650af216046d3899682cb0b940b1816902ca190435185610c7107c600a8129094905960b4816303260f3c4f08b2d08423afc2138271094e0c54726857f02ca39a40f888d7122623a458ccd7314dd07c632587e50fc628a44f989d51632308c0f84b199c8a29a24f0c57702c508061008926928324ac46b8925163223a22a9c2b311d115060248ed68617) (ReplayFast.packedGroup 6 0x2bd410c42e580ba0b923f4c7e900c5372e26d8b6486d70dac6e580629c9713843504e4793fe1e6271ac6971c6a127a072c0e50075372e31b83a51b9538d6742829505c538360658dcc9bf739242184d7995be227a688c46b1165337e095807c98c311f42144be18ff2351a50bc9ff116926be05080bc8eaf18a43ab85b2931b17744c04259931a2f820ccc97b09d503e607c858b06b6066446c82590976249c496850d1266211c4568a170c9a1e7c3fd87e50fd628a4515897b162629dc1ed88c516ae11f447582b3034209a405b87c19532129c21543db88d628cc0c084b10966141c357877b08160f7c1ed474788fa366230ac5df18c10ad60f1825a84b3285c3fd87510e8e066407c89271266211c45689af056a23ec1518a37158616e461585c30b8a127c08682ad15421b3435787190dca1c8c12c88eb194209341108e1119be077212cc49b074a127c0b28d110c2a16ac21882130ae5062e00282590316056215ac0f90332249c496850d142e1fec4d787c11266211c45682871bf630ac4988d790ce60ad409e849b071e26542ce85df0c9a1f945148af9096238260c58c609bf72b4c36487dd1bdb07bc5e8829d02da048c6ddcc0103d526be2538d7913fe26bc47d4a178332285c4994d79926630ac59949af935e17346a349af877235e40f58dbb0fba0eac4d74d79825235e43104dbb83d635bc3ee81ed0d7d36b6094829c9b2308a431449d98a7627645934d8b84660a62626cc010be631326bcc1e70539357626388fc9a9f023c045850887c320ac44889050bb61a041f08ea29a7b0ce42538df303f62d0c4048807101a299c58189f30d862adc22286750a06179c0a88d8a9a632f443b087df0b9a30041d68df31a61250e0478089112a0ce41b742ab8336077207ac2ab01e916f62de89431a39171e2e384a48557171415586729a5301f41d841eb8a5e057400985f303d5327e29683ad0ff12a764ff88ec91270e94449488383820e942da43b98a5a0eb40ae82d103e107066b680628333066407c88d7124a0ee40cc81c10b72235c07c89251256162c2e68c010fd234a4474478f8ef61e3a0e0c19911ae03e449281c1077324bc612892a838303e40cc81c111ae249447481a107711d865e887df0a5a38321dcc8e90aa622a443c884315c22c9c39781368383066407c8165124a24ac46b858b16ae230c1dc88f9038231e21a0c5e5067a155a0e0c4bb1c7211bc1a08cf9085e37cc06484250a5e079465981950be607021dcccc90a1a2d1c15e88830d0a2024406880f0f52299c36186c114ee2d5c46188a910860d6c0c0851b05ea08fc15b8a9d1226216c28183b90cde014c3b08536984733cc18e4a9d99f237cc0f382129107308c2ec80928f1f251c205817b0a09171e449812b0fbd13e653b8943191d066607c858b033213e42e385b90b9a30043f488e30dc72a7432645c781f213e4468892110da22740cc858d1a7a238c32687e50fc61fbc4f98a2b13aa1b045fb8c9f1712294c34285e7059e251c4a782b315321b8c3c784b10b8e067412182af04d22ad44414d479be6081264fc0f909f234f4471864d0fde1b043f189d50fca27cc00188f310da227441b8c9f129e2a6416684f509622dbc64143418a5a0eb41a04d3d81f213e40cc81650b162d5c43f864b0fde1b043f189d5117a33244e288f3168e0af464f8684949b236c57788c88fd337cc17280cf1d2113e652680f90b16066466484bb0fd2390c23784f90b9a37cc3108573085913e63f48d3d11ea3a2415184f89a7b19343f189d50596327a664c5cb074a104419384b507a91fa63f4888510aa207c32687e50fd61f8c4f98aab12f627546478cdb19051fa632682cb0fde1b043f48cc91a4f022c04682f69a23127c3648db508623a147354cc98fd625ec3c9850d14fe1f945148a4913e62aac6414c9f82ca03e42c581990d061764611c4bb193e2b4c1028cf9098e308a64fcdf303ce3adc2d94c95802216521edc3db0aad03d615680f4987b08a42d94b4785320a5c0918c3c876f1fb436187e5145206042358b470a120edc5744c8f8b8a36ea643c0d301ed204629688109907132c26689470d5e31ee25982b70ce91e4e0d885e70f251fa63f786c10fca28a43f44c43877e14da61ec1e700c5308e0f38cb312c200725f2c7ef0d821f944f982b71a4e19d2555c9f31452170c6ae8ae894ff00dc01a855a94470e941ea45618486288a0ccc0f90b1638ec2b08199124623545558a7f0fc6275449486810bce294c41f8875114a0d6c3f287ed142a28a44f986c314ee2c4c5ab88c108d62f1c5f28c098962170c3384be580a61abc3be894708160a3c2834b13862a2c4c0b14aab833224a407c8e3b1556162a3f4c5a10fd12aae53f84bb098e24443f5897b11aa2aac46a846f0fc6255c3f5897b0366156c13d832f01a61142555c67f1615066607c8aab11a629344908e3b090a19343f285bb1076228451489f30f7e2be455d8bad1586081c0cc83bd027a1b44029871f0eea2cd44ca859d0bc60a8c0ed4b3587c60bf21f0c681100e1efc4f988090f522cd457c8abb158626541de8207027a0f8463d82fc955719343f189d515551d8667987610639097e2dd8a2913e616f472d8af91586097c6bc4bbd83422be25d2cb0b11a113563df89f3175a13544ca4b8b91ca24845c0c2b31585)) (q (ReplayFast.packedGroup 6 0xf6c25d858b054a192c3f287eb0fc61fb44bd89570f0e1b0c62f81b1106e2484468890d036638942ad8439093a110412a825707310f6e07b80f9032209641bf82051c76162c152864b03621f943f587e3106e227449088d1121a25ec4ab8e2503662c2c2ad85d908721a8424e82bd04aa095c13d839981be2522152ca7910cd06c632587e514522c4c74840f781f2064412c837f040a38ec4918929114a21d441f891108ba192c3f287eb0fda28a44bd8a250d862c4c2c5835b16ae235438488c114ee13242628181054a129c25884b308621abc05b894701ee06c421d855a854b06043f28a2914ee1fbc36087ed0d860edc284840b0ef21dec36a86af0482349212fc013002a1f1212cc20501f206442c5837f0c9a1f943f1878706b60a9425d82590fda1b0c3f5897b13e638ec5c5825f106e22744718a99129e129c2dc85c102ca0f6c63088bc84bf19343f686c30fc61e1c3f289f304be2eb2152c58b0c9a1fac4bd80f9054a0a1c1028e3b1aaa17647358b81174a24820c8c2a5040a38240c8884c804f2eb455d8ac30b762be401383bd027a081c14b8aa103a61dc42cc83990b39064607c86890d22136c27084df0c2e059430e863903220c4400a8c270da60f543f481df04b5213607c8e0909b612ec1028e3b0c9a1f943f587e30fda25ec4ab87870d86162c1ad884d04b23a2c12fc9f3145238ec5c58e5b15862be452483bd027a308c42b825f03422212611c9f3158628a457c82071cb6317c12f86cd11be1d7c6114259945238ec491892911ce229441f88d51222396c53b87b50342117467985c304b13a8e4bc855a9c13162c704861702ca3a465ab8ea29c13162c07c82a50c2608146aace6b0c9a1f8c4ab87eb12f61f941438e3b1aaa2e04426c92111a22434471824b10992e0674584a709360e3c32687e50f7e27cc5148e3b1cb62e2c56185bb15f213545c08027077a04f42ce82070bbe22247044e8b8c9a1f944f98e8b1532238a745c9f3175939ae4738e4d856637226aac643179e34dc50142738ab609cc3ad41938c86064c6aa844e9643177c36a4ae3921a3a3445e4ab79d2224424a2c417083225e249bc4231bbd169e49b801515c50df6129828c854b19342d3835b06fa12ec07c8ab706fe081471d87e50fd61fb451489f312f61b0c17482a5094e1d1c43389448b4f0df425d80f9156e0dfc1028e3b1cd2192c3f28a2913e60ba415284a70da6058c58985b9146e23ca1bec0f9156e0dfc1028b210c9a38ec3f287eb0fc61fb451489f30f7e25ec4ab8a2505d2129c1be87470b4e2484591c8d10cc223ca2d3c37f10ce126c1c7849f162610c405b8e7f02da1a842ec830b132a3a421bec9f305d2129c3a28a2b1c9a0df42d34b219cd2192c3f289f314561d1417484a7093613dc3698e4c86ff136c3218dcb109208642fe8b2106fe11bc0b44b2189b605c40b6819309492ade32687e513e603e459084db0976081430b81651c760ba425382a50da61b6c1ad8b570c961f943f587ed145225ec361894598be251441b892111e6248c45e8a370b820f6a4a2cc5f128a307c384c929107e235438488c0928b209c47a88c9116a1c2653b83da854b0ba471d870906b619343f287e314561e1c4a28837113a21b446888f3121a38dc47182a5054226ac5fb84b1049a09940cb8aa10f0a33845644945945628a472d8ab7146e0a8c2dd8535128a239a55bca291cb6009c46d888d04be23da384c2e91cd2192c3f287eb0fc61fb43f78a151ba228ac4bd87870d861b0433783bf18be1c24591883710da2484479890d11c6248c5f68bf7156e170435785dd0bbe251a591c5bb0b8a24a44738875107e23dc4888a9b13561f1c67f8e6a96433a2c591861702ca2c842184ea3850a09aa74dc66111a13a464608e8d83022ed2745c4a7040a3a263268e818fca398e4f982e89647185c0b282050c9a1f944f98a2b0e8a2c8c7264e53854209344c14e4d893e04341748431016e39346e1ca371b8539365cf866f1ca6387a0c9c64306ee064a591c9f3094e0ba22cac4b7164508161028c011c9a048c07c85cd0b7237f425b8d4712aa128c2708ef7075a395c08980130f8a1ed42ca4e5785be2f4403d4e4d840a16e46fe864d0fca27cc526ca3711e623d42868a4c9ba31f944f98a370fca27cc6e1c94f11b52c8e24f811d1d4e0daa410c0111ba6044c740859486d7393424f4205840a03e46fe8dc3104237443d784e103d6137c0b2858b1d9e07ac3d7807b1646398c1b54b238bde2c8c75a869c9ba313840f585ef1cad208607c8dc31c9617bc6fe869b0d4218dc7388dd10b620eb44108e349b87370c2c54e6b833610643544e5d802200547234dc381f237f410281650bde370c26f84e103d6395c3d78ecf199201ec72e80631cc70484063842b029611f40c24e5d83c2096a72bc4e109be37cc24988391cae14b47674dc3999208140b280f90bde370c3648e55893e3a14726ce7f0861370e6fe82051043129c63942059bfa03e43268dc30fca37cc1028a2b1dee1ebc27081eb0fae1f143d182b31041335e66b84df0825392e02f806106d5335e2f7869b0d4218dc6e8815d19ad1ebe29683ad0f5d20861258820964717bc65980610c6e2c8c0ae85b118ce0eb471a8e4b1d9d370e07c85ef1966079c4b085b10b660eac57a82bd05be0b846e14af58c6e) (q (ReplayFast.packedGroup 6 0x1ddc3d489f3082e106457c8acb055a067a100c63f08e2080447282a910a508065308de7117d03d6307800d0b0638ec2c4820101ea24c461583e1122a23ec4848339115a21f442388d909d6269c12987b312f60c6c18b8759145227cc20c82ad12b90f8647d88d91c763464197831e81eb00342c485830c1e080471d848514460f8453188f7107e21d4452891108b6131c67b8d3d0006307448884c708b60ce446a88a510ea20fc4608b2b1a820c6c3d287f514ee03d41568a3f154220245338b03088a1e4c06c86d494c7121400685890b06183c1008e3b14460f842dd85db18ca298a1f0cd5d07c1298e4778db114b9288e68c832f13c216ec2ed88a714c61ecc18a89f31b1a129c33849e191ee0c7c46a49a78b762aec53187a50bb6269c27540eb803203aa4d6c44f0dea219a4c0c9150bb6244249bcd1311d51ef648285db12111d8672889268c1f00342c185890d4a18ec2b3837f10921a6c2ec85fd0c1e05940c984a7096a12dc2d3816d094a0e3c3de893711de1d8418547bd91ea248449485bb132a1ef451b49379c76221c3fd82e8910f1cec58188868ec31ecc3dd87bf0e821d844ca8e9a910f29742c9486789363784252484d81b609e23f4c253054628dc15f8e148ef30fec1d847619252198446a474980be0ec2384c91112e62302350c5230c71184e4778e8d11690e9e0408019074e04b425245d7822626ac6e94217857e25ca0a7c2f305ea085c0a789ac87730ef462142d191c6143447240b381662e5425283c5093d058e6538df281f3094c6e740f782ce05c4084406d8c8634da006c0f7001a01b407b83b9001b03dc168892b01f2058c3558585120e136c489833911f2235c006892f0a2a0c7e330897d15810b4607b82d10bae01b607c84db09c2137c2c286ab001a184c036831f0baa28846f9886f0862032c241406d81f2161431b8525177201b2309c0f90c2e1a44563831e8baf03dc1dc82d080db004403643f585c2306403c43b981f216541dc8585063e14944f08ac707ea24f416f82e100d916562ea8ad714410fd607c83b90a4614944f083db927a01f21dcc5210bde0df62e485b103ce351a168c0f902c603dc2c286ab05a10c3e29085ef0b92392c66b8edc85a3136c49c864b0fca27cc26f835705a21b4c17284a7092628842a688870a4a24f472342d19272192c3f189570fca27cc3238dd1173e129c33789831aae236a0b1c0f70d5603e40b182190c6e0b44350860f0a990b4607b86ab01f2058c10c86370c2e1532136c8f505460df212cc3c5094907e608982a91ba5058e0b180f70d56064c25b8df301f203dc3558a2116be153475a86370a4a1a6c0fc8eb282c703dc35581931be6185c75a80f70d56064c30b8b5f02c5064e24f843102da39fa0b1c6171be6153412d852503f103de07b80f904b2064c5d782d1125e0b7c26d89131256249428688a9090a009c377830f02c60f4413685d685a30b4460081231ae90b460f685fd05be0b4457a85b283632ebc2fe82df1a62309c77b419381ee03e412c892b124a14344548485032608643218b59183206c430b861302ca1d8449780270dde0c3e07b892f124a0c3c12588e90b2a1b6c3698b570862230c05b8e8c804f28a44f987bf004d0c3e07b892f124a24ac1dc830f08621b4c36d8b57016e230c46b818101b606cc6b28bb4877324ac28684a707722eb419e85dd1b6d0ee62dd892b0a1a22a442184a707b62eb45b082c90ff6105c20c89790e762c0c1fa419381ee03e412c82df05c20aec2fd819306fe212431b83b882bb0eac0ae8b3d12a90ee648980f905be0b8415d82b50772171e1258dfd11d11656489892b0a1a129c5d687fb0f521bc458986db04e202dc0668e8d11850ee649780f905be0b8415d83d7057a249449583db15a6127c71f8952861f249449785bb11d2154c75c8ccb1ac50ad61d58be08327185c0b280f90d16187407b825905be0b8415d82bd124a24ac1dc892f0326244c2ca824b11d20b9431c830f0a620ad46f98063073a126a187c311061e38c22cac2df05c20aec30b83b9125e0f5c15e83db093e126c09182950ab30e746d243db8b76143445488791086129c5d68b610ff6105c39d8b6283270f5c49580f91a6e241c0c984a7175a1fec40087a90e5e1cec3608abb062e1564474824b07b515661388e1b126d0f6e454884311d2154c5d08d8305ea099404d815112f1064e569849b0dea064a1dcc3ab0772171a0d8c50d0d420f6c2f781b10f650576600815c836306c449743db8d4217642ac81b311ad096612c80f7124a23e41518ac30ff60e0639d83da854b190c5e7425981ee23e449580f9125e17bc12c859507021a7431b82bf04a60a94051c2a313e61d1451b828b0b72028a1c0c0f712560e04152c73905490e0607b80f9175e08cc11684df0bde24ac492850d145227cc5898a3713fe16e42538e010eae0e0421445958bde23e415186a10d36165415e8637180216c42d78e711c96074c1d68e3504a60a2c2538749100219d212cc0f7125e03e449282590b331ce447c83db92560a9633088d684b3185c0b2861d11f227cc51589ff094e1ebc511825909c207ac3ef88d7108236d447442598f5e05942f78e54840b094c3c28417083226044bc84c9179506c626a85d90d4106464508943112103de07c819104b20dfc1028e3b01ee) (ReplayFast.packedGroup 6 0x381c31d8e3b0e9213842b3816d094a2e744f0c3110c711d2628c8d85164e357c6e98c9504a61d92289c63b131e1a7427082e281a318ec10a8e07177217f45f0898f1b9608b425d8c1d0b0638ec068847f14c2159425384b5082638042dc851311a623d44908a9511c9144e71d86470ff61ffc3d4873b0ed2299c5818e350d8635fc2898db081a3381c31d8bb90bfa372c5f0822d183a263c25d80d10c71197e45e88f30e6e24321f0c8bf121e1cdc47a435d8ff6200437886c10722184a068c583042a38c406883e1094e12d42098e010b7238ec17487fb0ffe20043d4873b0ed2299c58186c30d8235fc6d8865f06ba144e2c98537062e14f419c8a7f13c229046ec845b0bba144c20c8191088a140c35881510db1197e3fd88010cbe1b041aec8bf039223d2068cafd057a383c0688459094e12d42098e010b7238ec32387fb0ffe20043d4873b14ce2c0c36186c10b2636c457b8d9717822c6c1ae88cd188a22c2068c4311c92034418887489c6b38ec397865f1bb7376c47a4e318a860592713c4df147126ee2c389ba93f7137c4fd4e2585ca018a70ac765067218bc5e24765867206cc06d8765158137e62be8df89c1b0d4411c4e099b9e0c3411c43a7894a126c0a183a69bf317d46fa48978036004c1a8860b112d120613f8480831f14ac0098e790c16063a6f8c60b00f60d0c5454af585be2bd21a5c609069615aa547ca8f002515b61fe84010ad508be117822b0ad9379e4718803921a200c45e4de3922a23ac40188c48f63079c2e685b084b304ac56982590f610cb611c8073065a15b24a5c34b12953786294852b007515c612588e2831f15b40dd818f1d3a37d211cc571047215aa6e7c3fb07ee15aa1c1c3f7070536de291852500f536c6486890112423b7c468472d8d0a1cb43394bfd97fa09221d0cad303d2077c1d0807a9b4b092c69e4c4d80fe02046264d9d907e21d445289629b1720dc436889d12c500ee01f803b08ad35d65838a689447288c47d4d699b160a723dec90112061ef404988ca9acb16ec4734d5d93e627926acc7fb1531355622784531aaa0d146ac4d41889e114c37a8d409ab728842a34d598d722e762528b9d093d2dde5bb8456914f3ac44534d579252024c46a4d55889e114c1868d418d72129269fc44f0dea126a584cb090d0534f663686749a6f18ec1e186a5109233946af475585962fbc534894719061abc400817f056e1d5232dcc43002639e432d4d3180ba26720e0c5cf038134962a681650a9133de31d83c30d4a21246728d8499cf18ec6734cf38b062bb2443c2c71291007e125801f110d339e1e186a51092044c672c4e119af0b8434f4ccb84961dda65ac18116ed329e170865a98cb1e9432d825f1887310c0958d748cb704a432d8c648f4b0b7c73c82e1002a1e92632c07f09c20fd4626c3ad03e1310e30381ed1cae14b41d685b6979f0b7c56d488784960b2c44347378302085c39b8bb495db148467340a38a2a142c0518aed12222f3c6af4aed8d4a18ec2c1879b13d61164317850b18862f3c57688c098872bb46c240a38a1a18c42858e3b11a230fc2f7866101461ce2576caed15fe085a61cc18119c9007e00f8d4c9847160c65a8c1d8c560f343124bcf8c762f3c5f0c6a50bfa1a72593c011002a004c3ec46b3964e09940cd86b2979f172473846cb8bc61b2a161c45d0585158e3228562959f190c56748a38bfe372c2938bab1146190c34d84e5012a08cc2db8e71078e01cc6d185748acb1594214401f806a007a4dbc45b136d287e3188a1e92db09344b64bc18a66397a2b1c00b0ac5057626f815c972b109c6fc4b818a2a38925b1c4db1bc50e16126838496bf12dc7064b3d80ba31321bdc24d06f52cd67558ad285db0bb43644b2b82ea3aea589c6371c4d2c1622d8df095eb19046ce4ad78a5e30e21dac3b5166911261fe84488753020c1d442fd876a0bf24b5c51f12d50c261848bc085870b0c0bd8d689593022c04682f8958f13240bd8502860b1e04182843d098a0e6a343c2cd0bce1a1a0eec09d03b9298e69f86469447231475288d90eb20e424d6c1811af1269e20c8ac892bb399c351493b8d4a159c31d898f0bf6281c0b6849f094a0f1435083b085ff286410bc253042d002617f8008910f1ddc09b406b80d604da037c06f04891de600c877909491fc63f88d8290a7000c46d4009833600223d2c0110f8919960d08a448cbf2c0c443830a87c310a4332826a863701e403e807b0b4d097e008825e81eb00342c4804901ea281c18d88f511a624b41f08e430006042c73982d504a6202439d8d80863703d40068a070b1201242c1831b121223ec1f0891506720b4c48a88d9021613ac12981b3118a1eec06d8d5a863703d40068a070b1201242c183e1063623cc722800302163a5a18dc5890a1a197c47788c911da0ce4263831b14d1197e024800302161e9432f8d5d18f222da3d2c8cd117227143acca190cc1197e16283390cbe22c41298d588cbf0ce4286831e8217033413f847f0215183e583827a87c318fc238820086372c145604201935a114a07ac00d0b0638ec30782010cbe185c0b280f511ea234c490892d125216ec54a8a3711ca200436089c5127622fa100c60f001a160c71d858901ea23d4469892110e222844968929120616ec1008e43121e39cc1298809100e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241476f88d48a630aa447241e9802607a473c82968893138426f8b1d002614c204ac969012907de527864a824f19045cd40958c822e6c04a84db024e07dc2538641014615945b385291bc2017c229893d08b211222b2c4db0c8218220fbc127012a17d415284db093613dc0c94127812a17d405184db0c822bd44bb8563069e115c22784730d72377424f84a704e2212467b864c8203049c5ce409592d217d40fb8101012a156432086a30c121594294832c8893063c22445658c821a8c1718609046e0d442b745598c82020465445458a5214ac03c41f78c822e6c0fb42198a8a05920fbc101012a190405185f504321a6c30b81650326129c6f981fb03ee0b8c320808102da2e74252801b0a520c346b041f78c8239a410c82bd0ab2063c489892f124a339447c850f175a094c3fd8b610e7610dc13b418f9d02192a080c1010aee063a080c5f50146138426f84bb012a07dc6fa8101094e37cc0fd85588203138426f85f503ee37d40518641112e025408083510ade08ac611802d1ace0f243134101809200642948e09151639242518307085604b40b586d30506120c09f810083ef028c734864109be138444b84bb012a07dc2538df303f615645d78b1d153d156673482151d02192c42188791152241c489892f124a143c17487fb0ffe1ea43618acb0a061404563817f18e907de32084df09c2225c04a80a303ee2ebc58e801107aa1b4c41041f783ee15646b381648ab3190426f84e1112e07dc03d80a3012a1a342b241f78146138404a801907aa1b4c0fb8449925e249446b8ce511f22a5447443d582ca388c69a812c83ef028c734864b0fc6255c3f289f30a5200642fa864109be138444b80950da607dc34e8c11046e15d41868e49094610ac0968483027e15020fbc529014617d427086410c3e1a440fb8575173e06a417482b50cde09d46e48ac3187d0ad651b88f311921ed446d41f780320c342b484a3047a04b402e81f6831f190428f8a7b064a112204ac641031e149c2ff8c4304b60ad450482e10129096e32084df09c202520c7c6410146063c2fa857707aa2bd410c869b05c2185c0b28559094e37cc25a894b16d614ac12d8d29127a21246acce691a6f192c67bc7e513e619d47478b2b99ee2eb4473425b894a0a5412d494b8a52252c00a45598c2e05942bb849b093e2b4c3698b8302460a542ac852b0a7e37943e287d70b761ed22acc55901290f560c785770c82028c26f84e1112e39a41ea84a71be6124c5958c27175e2a7e008825f153e1f6a613c2df184d2cae2fa852916562c744fc81df048e185c11e81650ad20c4a1eac64109c2137c44b818f0aee17d405183d506a230145d7801100ae025412f8c950fb636e471885bb15de1b4c3eb4c0580f604ac6b443d5831e17d4320852916562c744fc861f0c2e18741ea8499061a0a7c118857487ab0594294831309460f542b48123180a018a57dc9a70f8d0d2e5e38afa831f19040c78b9b09ee0d2c26f84e1151e3a542fa82391bea2a2c6d3807b025637521a5caf51d8613dc1a581f0831f19040c78af50bea1a8c1708df5069637d45db852b0c7133de5d68e4c909324bc49288d719ca143c5d688490ff52ede03e812b094a0fdc0de856e86971904294834a931319046e7852b12a5063e32080a309be13840c785f5176e37d434889891845339e2098626984710c421484830186308a672c92f0b762492623ce8f1c3d2ce647485531ac526266f984951311219e08982b3188d21263d48a150a7219340d088e88147381c051405f90ce0ec45ce805f1671112626f84e11c19028e051863b10921a942be85f50f36389c34d869d09c20b8c11b844906592126051863b0d4a21242be85f519ca2eda66fc17f05e92ede5db8df499531a8c0b68b9d094a0c3454546098c122572636c63b0d4a318a611c07b0a5218e2224c56f0a5211225f3c5f5131d0fd600c812b07ea03b4569842301692a562878a94963b137c270801495fb0acc6d2467b856619ec1258c6c95f7269c55046bb816e1aea50cc4df0c0a0eac15a84a50a5a337a4fdc011002a00e20a3c183028a051c216497398860fd43eb8113025627ea49dcaa10336269a3f8c50d0e91028e35280a28f4b148450e4543857e374a289c0c3085d0f8606d893a86ff32a410b42ff85fe0722068c4f701a216ca1aec8111b6a01ea051c63b014617bc34e82bd140e138425d837f1c0e2124024835d078634dc5938519192a116c19c81b307c2044c1598be71b061fc46c2873d047e25ec6118a410f490f8664a86390a16042c3a48d8486bb028c703830f0c7617bc34e82bd06fe21242898233045a1d5c2dc85cd180237cc06882e5085210c422c80b708fe0f8432f850d06ba28dc47788c911da1d2445a435d8ff60d743d488b1163622ca068c4f70a8616da051c63b1092034431d837f014611fc530879b0b0625cc6728ce7163a146400a8013192a097c12582b30fb616ec57d497386fe028c23f879b0b0618ec5308e0701a2144c07a85650bb213842538e351ab2044a1bfc37f1919028e70380d10c76028c6728d3719ee146400a801100262c9c3ed85150e92325249dc2771432382a3a4c7650c660bc234cc97314320e42051c0d10a26381c31d8afd0b0619a414086990d3e12ec27085191ba6028c3a4469985c61a6449d4afd81a2) (ReplayFast.packedGroup 6 0x210c47485531532092c6d287fb0eee028439d8b03082e35ac0c389250b2a26743088dee830f0ce41918a410bba25e207cc28703ee028c04a800d122624bc4958515120e22a443c801d0936127c569838f024604a430a85470da6249467288e901f2253c15d85bd0ff61ff41eb89530e762c0c3e1818714ba16742ef81db1ad61c6a0fbc449012a190c00e86bf0402081422c80f50cee07da1b1c32f06c62dda35fc44903ee2d9c10284b50c8637cc00e8095014600342e982939b4e386c5518d4083ef08142248643094e007404a8293040211640fb4293814608142248643096a37cc253801d012a00342e98b310525174e2ca89870c2200ec29183250a9511262e98095003a112407a80a31cd2081433bcb5d096a37cc25b84a705d234c42928523127a0c6a2e9c2050892028c73484f5894e07da224c2050892109c13882050892028c73484b51be6129c00e8095001a13d43278595064a1f941ce89f30ba6184609582590ef212941f78627041a1afa2e9ca990fad11260518e69040a37cc253801d012a003422482df05c2163c734864f03f61f943f587ed13e625ec36185d30c2238ec2b246118cea2eb433882b7121a240412f85bf158e297c1eb85df1b15174e4948bad1241163e2ca854e88930254051800d003a37f432784490c6e152c27ac64f0fca27cc14944498d3e1a8c30885d90a9e1fac4bd87e513e61a342248675175a3a3a224c911120a0c8c49142938cea19c454c8d651d1d081600e80950936127c37a8677040a007424f849b08922b740408e6d014608142248b95003a126c27b842d090603c456e83d71cd20254006849f021a0a4c73387d2852718dc5cf864f0fca1fac3f189f30e8a25ec4ab84f50ba6237446d88df11ce0a4c51b858f14bd174e5cf8a2b1db627cc349888d0ba51a4e5a28a368ba723bc47688f71ad60ce428a849d128a156a27ac64f0fca27cc32387ef0d8224a447288f50ba613d4552444981461b4c04a800d040a15a47348431016e2e7c32787e513e628ac1748dc30cde1122102c0950146003400e849f0936048c102861589ee3abc510839d8a4a1522102c01d093e048c04a80a3001a187c05186d3003a126c102849f02522e0c0918ad3050e39a404a838f0d260af43cc839d12a6018c0c381fb1cd2193c3f5897b0ed61f943df89f3145238ec6d88d5903220ee43468a490f722b0c2dd89950b3a04f430a47998026219a349c01d0936127c0948b8302462b4c04a84850c9e1f943f5876b0d260e7477889528d2738ec28c8b270026097c4a180270fb519de3218d3f0aeb115c23986b88743091c67342058106007424d8add00fe0dac07cc3a10d89007626f801d096a104c6f984a70146025426d84e1001a03e415d8907122624bc49585fd048e309c19c8515183a189c47c82a30d2216e41078677047a2ea43fd40f9812a028c00684df003a12d42098df303f612dc25384db1cd203e42fe8247184e189c510818e81f3138426f84db09762c7428c8d5f00222c9c00983390fb60214017874b0c961f8c3f68a1515521b0c3e385dd0bbe2b1c36a401d803a138426f84db09760254051800d01f20aec47c82a3040a151c711832b021a104c34985b90fd1081648989071cd215d436983151d7103e604a80a3001a007426d8e6901f215a45ca8e23064a0cac27084df09b612ec3cc85191abe004459380131ba60ce43ed80850e96192c28a87e50fd61f8c4bd8aa90ab61774102479989be104c34985b904e21a5e6e886528d2717f431186270d12091c03181211b6e18e22e9c83b1142243c47288f50a62093452a8d510fca1f8c50a85c10b7e28ac3c38bc70d6a09943738ce28ad31b4c21884290906030c2a585230a4a1e6472987d681f3007405184db097602547348569062a388c08680f912422434480892311e60ce4151864b0fca1f8c4f987450f0e2aa451b8dd90b1e18cc14840f98ba624a441f8875114a244448288f70c960ce43f587e30ed6255c3c38aa906ce33fc1ef80f88ba716ec2e986098c96261457445d391ea0a8c77045698da638ec7348b9f0c9e1f943f68dd113e628ac3c286c30c8e3b6c62f83bf0cde112405b813b014210ac24180f1017a1b9c35a85c50b82248a224cc4704ca359200ec4e109be136c25d80950146121400e82bb05be112427080a309be007415d8095001a136c2b489870a8e326c1928daf00f5151e21884290906032c0618a211bde151a224c92f1226241c734892519ca15d4483892b12260ce428a88a9108639a43698027062a1e243d98e5919fe11222bac92b124a339419c892f0a2a22a442188e90aa6253c75c87fb0fea0c5c5338b0315521126222898d0ab5007604a80a3001a007422485698d261a2431b84df1522188c2e986091441112604a80a3003a1a5c26d8e69090a15a200ec0a309b639a425d80950aea326c7118daf02461124192832b130e1d2c03187db003a1f64042802f0f9a07ec19c8bcb0ca6037c3f18a1515521f1c2ee8b208893025405184db1cd2121431c844905be15a632587eb0ed606444bd87e51c7615a2346cb8b125115d604a80a3001a136c2ba84310852120c065861f9442153a304c4df0246128c6b48b1d076115d626d80a30da6025426f84bb090a39a432787ed0d86317c3f5897b0fca38ec50185699b62009c2b2c9291222)) (q (ReplayFast.packedGroup 6 0x76061847d085500260048095003a062407a818b014605a4004801d0bde062447c809501ea24940c9811d03ee129c474888f0ff61cbc42088d68327028c0b48009003a17bc0c488f9012a03d40c984a7096e37cc25a8c0103f20eac0ae81ab0b6618dc47481d30d8e0af44b641f987420aea0c9c009003a06240c941918f62351a0b4c01d0012025405185ef001a06440fb818b02d107de040811d096e37cc25a8c011966104c313820d12c2069649e807882d306440c480950146003400485ef003a064c25b8df3180206ac0b481a4835732cc1d583a707b506460c480950146003400485ef003a062c0d582a505da06441a9816902e227320c8c5ef12aa0eac25b8df316c630041f8820482d3002400e85ef054a0254321819102d106ae00485ef012a028c006818b003a06ac04081f70d4618dc08e84b71be612d46008413040216c208ec6c90936127c1d2811d18023a120fbc009012a028c0068189031606ac734801d02da13d424f41ab814639a400481890c961f944f981ab12aa129c32341ab81460696734864b0fca27cc0c4809501460034004801d0bde064c25384b71be630046598e5d001217bc00e81910d4618dc63341938d923b0c1b5419185da08b47618193096e12d46008ce6831714846974189812a028c004801d0bde351c0ac87b10c6e1a8c6fe8a0282b318141d5899b1431053e1b4849e81f30ef41b3409983a6056200ec0a30012137c2f78095001a00745d7892b036223e414984db09c212ec04c86d3062a053c3d780f90a42398418740f989ee00b42d983c903490266006892b120e244c19c88f91cd20d5c47480f9062a23e4151892b120e00340a781890ea61ff4447809906ce1d9c514818b0a421a4a0c5c315128106263d5876b06ce10143138229128214842d8414f8b72172473e89250f562ba207cc24d120e244c19c88a910f2210c73488110a8e2494286895f03ee16e407c8e7d0f562b2a07cc5b9180239f409787ab0a72068c49d4099880a13fc1c08626803b025405184db1cd2137c0c4831509c212ec19b80990c961fac00e876b00222c9c0098d5f0322062a00ec01d0fc6255c00484db09be028c04a8e6903120c542f7800d052607e42c9401d8146136c73484bb0fda1b0c62f87e312ae1fac3b587e513e6002426f84e1012a062418a80f901320cdc2f7800d052607e400e85b903d601ec0648d7f09760ce45e5836701a6101405a8627093230f200eca37104e007447740998146136c734864b012a002405184db1cd2137c2f7800d0526062418a81f911ea138428c83370976163424287e50fc61fbc50a89f30e8a255c3608bc7146e16e40f5807b0132234c47a82a3057e094c62781ab04da07fc0a7828a866f025400480a309be17bc00682930a5a0eb43d78b1d0b6e0f34114862b0d12305a161c7e911e907e627084df09b612ec621865b166a2c7459385191abe1d2c0c5c085003903e60c483150012137c2f780950146003414984db1cd2138425d80f907be062c1618dd300222c9c0098d5f022607e43a58085005e0ce45e58a55049a1fdc110809b0fca1fac3f187ed0fde28544f98a2b0ed61e1c36186c1178e39744d5836719fe320410484ff199e3712161c58d090a085419b882b112223f446e88ed14aa0a8412687e50fc628546e882c3178e27cc51587450f0e2a744d582650962082467086d10d6a1c7c37f81fd022e0dea19bc5ef0c961fac3b581910fde1b043f686c30fca28ac4f98dd1042a3204224882f10ca23bc46f82ad135608245f686af128e101c19b8366889316e432587ef0d821fac3b587e513e60ce41b384050c8e189c33784ff070308fc17c418b890a20ec43888a11206243c47288f50a6214641c08a550b721f943f187ed142a2f1c0f58a2b0e8a1e1c361807b135633fc640809904122a8437c818b0d510f7e3d785b90d2d0e064878dd114a903e627084df09b612ec6218b1d01f1062600484df0bde0254051800d0526136c734835709c212ec40886d301f20622149c4b71be612d42498c01082608162d98201841a189a0c4c357102239a43258189164e37442dc81f783d607da0c4ce69001a15a40c4864b0fd61dac0c887ed0d861f8c3c387e5145627cc1ab88111ba216e40f581f71ba600446af811304be175c1568c81010a00bc54d8d1d127507de41e807a834b08a4313418991ca23d429889211942234a07ccc430cb6004459385191abe044c125874b010a00bc19c8a5505661f943f587e3142a28ac4bd878704c62a6c31787f70ab608240c48afa803b192c3f187870fd625ec3b58339179633fc54d83671552029c06f862f07be3a8a004c0f90c86028c0fb801d012a002410088f908e6069446141fb8baa153a0d2c1c907021d420c3cea914b23032004c0f90c8610d405181f7012a24bc00e8485001a061c2538df3096a174c4928ce500120a4c5b340099256145443c884311d2154c54c87fb0f521cbc1258da504c62d8455d80a10011061e32180950936127c69f86f50ae903e604a80a303ee241c4958913067224bc28a80f911f20c7c46b40f983ee028c04a800d122639a4495892f120e22a443c801d01f2129c25b8df3096a07ec0c3825d034a249438e8d30834b0ce45d687fb0ffe1ea458186c315f20c8c5208ac70bbe17740d28703128d061e49785151152) (ReplayFast.packedGroup 6 0x216c07782bd05be2d340048641012e37d42958bb681df028c00484a706521a8c32081aa8167002405982df001601b40b580ef1a561842059cc19054a03ba013c01d0012005c19483150146062c24d849f15a62b744c48129024601b40b5802710b60ecc15e80b311d2244c10088c2816738ec32787e50fc61fb45148957144a379c55d89d111ce2adc1308708804f06ec05b802711d233941258b38804f19343f28a2914562f041d34017814600240c58027096e187c0598027094e005c04e411791d223e4461888f02ee327204ec0a3003a12145cf81e910b607ec0a08169031e0274099815b022e21e4454892f11d223e449289130df6143c2628e2914c610dc5d040b3804e12d425b8017003a028c004818b016628841ce854b061e148c18d40b3804e129c00b80a3016617d402b40b38012009c25a84b7094e005c059801d0146062c096855900ad053e17684a4825b002423e85a7025a0c3c5a441058aa6061c4614017803a005c05180090316163a00bc0a30012062c00e8189002e04140f480b3056a07fa00bc009002e053a0ffc85b094e062c0ff840f008e0e1c1a381ab9a6e23a44928ce50aa624ac73d88d683130024051818b003a02cc0d58459093e04a4569849b020a07fc20783f7031108060c0824b07c1041600e80a30012062c23e814f056a04120a7c259025604b42524105803a0024051818b016611f40d584b7094e04140f8806d01de38dc0dd80b7029e19344fa8b2a83e3005415d8013173a10940f8410588fa060c0ff820100da0a0c05b80ef020908060a7864f0fca27cc5158b2b074d07fe00a87988357126c24f8ad302522e0c0968013076200fc4fd8411182504b620783828167028c00e80090316020c03f8027094e12dc0d5812d003202cc5ce810d1cfe06ec0f4885b0c3e07ee0c783bc83d30024321846f1aa906ee0c1847d079904b60d58027096a01fc041801d014600240c58b4907620c442a580a30012062c2fe8083004e12d403f801d03562d241d884b7025a0bb40dd84a700ad06ee3208a8a83570a4c013414f91d2339433d4027829e0076013893d0039038e1078626803b038c01384df09c20044613801d094e002419480a31d12235c47488f90cca24920c5c57f001905e647488f907be2492071c4df09c2009c0088009003a0c9c711812100c6091c08680e301460ca464d85fd09b6363c775885b06f216e409f88e911f20afc70b413f8316193a00ec009004e00742c2813f096e187a09fc0090b0a10c4063861e80af398c7448598803b137c27080270022007461384a709b612ec00480a3061e015a00ec4df004e138400880e30146136c0048027003a216c21880b7027d038e095898a804f138426f84db0012028c01383150652273c00480270642038c27084df00f607a40ff405790b605a2013c0e309c2137c26d800901460b9436d8027163a015c009803f13f61f6c042874b035600341c3841100c607ec26f84e10a32002426d8d5f01462ebc25d825f0c961f943f187ed13e6255c3c38a25175a129c0bc41ab8bea15fc2b7402781c60b9400480271b6e2884544402781c600245ab84db01461b6c25d8027094e309c0b4c16911f2244c461837f05d105a632787e513e628cc50b4141831e0cda013c0e3086202dc0048b5709b6028c36d84bb090a009c09fc65f066e193c3f287ed13e6289455b8c1f0c25009e05b82df035605a409f88a9125e249448988c31d1a009c377413f8c9e1f943f68a250d862b8c55b8c5f004d038e27084df09b6002405180e3062a0ca44e7800901c60c8419480a309b601ec09f84a7096e37cc24a8427028234ec0dd885b1cc61ce43f2864f11f2085c489414185be08d209fc0e31c460434004832100f617f419483150146138426d813f10b605041ea820107430e841dec8f919ca1fa21d0cb9f0c9e1f943f18a2913e61d144ab868d05d2064c3048abb0cde312209fc0e31c460024190807b0146136c0a08b95185204fc0ddc47d18220f320a0c4e109be07a2071c4e109be136c25d8009014606ec5d78b1d00261f6c431803f13f6038c12f8585070e101420883b10ca21fb43618501094e128c22581410861038e00981130a1e16ec07141bb801206ec2c28db7143906ee00483a1092606ec05183bd07b70f6c47488f9124a33941efc92b108a235a1edc4a71d110f361418104837702540dd43bd984e0e8210bc21711850e9e2b88c4683ef222440c8884837707dc54081bb00f50e8626d8009014610a4225843108fa02dc0a08d69062710a422c831281c72bbc3d1407781c601da1b9cab511690da676386208327064c471436789c2137c29780130c0e20e212dc4e109be190429385ff1da6096c427837304010cf60ac8ca700210c3e23e851284db028c094826d05750c065cf830f15b2184a0bcc429086211f405b8d85181e31145da8419060210e419e817912f10c4e189833791f2244c39b88c28627192c3f68a250c26394c187c8b31d1a237a176c3f7061a2e720a7c00918c2053a00bc00908de11f400b83f4856b0b8423041f1892e04a40f8801310c50a4e6f981df0d8909b66af8d850302194c5138bb48403190404a8a8c83ff2e5413841f9861a30b20fbc343062506ae2858b6b1c75064e61f880283171f944f982b48313011c1c3416996d60256294852b00f5))) (q (q (ReplayFast.packedGroup 6 0x28c2fb8016842707fc4c880811bb907ee0fd8ddc841f35a4175420582e63772100c4a71b1907fe238863f19de28320fdc08102e6264468c40af8c7e10bc70780af00322834774845483f3036c22f881c83e3092c493872f0566098c0d088d883d72a1c12180bb0d5d07a623f8d2d150906ee28e878480d70acc03541b18a1a2bc20d5c4e9001213ba0d2c2410582146a0c9c5871bd1063e317874883132454542863f1b1a19b45aa86aa830f10d448f8c5109562d3a0bcc0c9132e390429487dc82ef0acc1658a99026e2004397873b0d82098c6b88d4c82d70974323416985961edc0aec73b026d056647c838511d1054e28f8b8e8283054c0a88276827f17344358624825b19045cc411d8b7e17043664117802a004400987da820b1904305869a820718dc69240ef861a0d42059c1291739028e28f85770ad50276073847680ef17bc351405f8366073a02bc6cd15421ac402b80dd1a1d015e36a86a901ba2f7a01dc2bf11ed009e1518cba803b147c6cd40178af2147c11c400980ae37cc00b85ef096e30046598c9f003a069401d8009002e17bc051818b00ae37cc25b8c0101de32cc64f84a7004e0aec008800b1ba600fc4ff89cd1d421fea01dc01d0012005c2f780a30316015c6f984b7180203bc6598c9f004e329c19e827113f600fc21384230711007602b8df3002e17bc25b8c011966327c2538027003a028c004818b1992017c01d80791d0a31cc47c8077057e045a01dc017014600240c5801d004e015c02f85ef1be612dc60080ef1966327c253809d0576004401d80b281df103c1d58204816739743c58d5e813b17bc31b815d0b62150c0898dd303a625b202fc5ef014605640c88ca71bea017a02bc017003a17bc08e802712aa002404e87471b0a302c00986c901460aec005803f139a218c6af874b005e02140c580570302193c3f287ef13e61b040598dd31cba28dc156839109622dbc35782c10df902ce004809d0e8e005c00e85ef023a009c605895500261b2405182bb001600fc4e68863093e2b54136409d802e2554013801d0bde0474089800b18161b24009803f139a357c05182bb093e043452a87e50e8a02746e985431401027600b89550146009c00e85ef023a00240c58df50322017e31b8a030d45009e00b8027096e37cc60081e11d31009e00e8017188601fc24f8e7f04e2005c621807f003a127c73f800900be009c237842c80bf007424f810d002e1b24621807f0012028c47c82bf01de0412013c009004e028c00e849f002e1b242f7818b00be310c194831500fe39fc0868cc901de10b442d864f01661f943f181211452255c03d819303d616e457482c280bf01fc04186411412149c1964027802e310c03f836b003b138426f84db0976028c004818b002e17bc00e8027175e2c746fa80110016004c4fd8c2d10c6015c6c280cd08fa051c0814057802627ec6fa85191466060432787e50fda1fbc51486c30d82141c202838706b20c54194825f15d216e4337838106f1009e00b805f002e00740518009031633242f78747004e02740678b24804f138400e80090e8e06140518017031633242f786891652009c190807b019210b402b80b39802018c1238378804f2ca462184db001210c46da835d1c9237c40fc401d802e0074013805f9be6124c59e401d801200741908329062a028c27084df09b612ec0c580170bde2ebc0898df50022004c6af851904be092c4318085005e1d2c52a850d0c1227443f28a150b8617140cd834b0f09009e00480a30316005c66485ef00be02745af80170bde002466480a30316017c04e8027003a0c8419484e109b6216c0c2805704b601ec0f585b9027e05e204ecc0100c6091c312405f804e002400e83210652138426d8017014602cc077885b030a017c47c8913013a015c3ef825b03d616e40bc409d80120c8407780a3118617bc6008379085a02dc39b405f89c2002400b801d064203bc0c2802701660ca426d80a3013a015c12d807b0a5e017a04ec009002e332404e40ef9b1e2d7c6dd807a8167332430d824703d6018c03d8b5f030a015a013c009003a0c84194831509c2137c26d84bb0146062c00b85ef0b1a12140d88c430cb60cf4632897310c637d46af8519010a00bc3a5864f0a1a092c15987e30fda182411083dd0f0e1b0c2e185c519fa33840cd8aa10ee21aa44d3833b0609007627084df0146005c2f7801d004e37cc1b381630926327c59e8821175d0276600806303c2084a02fc85b0c961f943f689f31456289418080b70296126476485b91499015e09089e8804f009c00e84db014610c405b8312804f3184004401d89c2137c26d84bb014600240c580170362310c32d833d163a27ec431803f0c9e0e1c1c487ed080a11f43618aa71b09005e0518dfd0012005c194801d0146009c02b85f50d2a0f6c24d4057804e002400b83290166129c04e8017016612dc0138b9500120c8400e80a300ae1a8c6a18e6700be06ea02bc017094e009c00483290146190402b40b38166028c004801d002e126c56e806d10b6127c086802706520c5473387d30c820e82059c009002e009c5ca8dcc804f002400b83210652007405180270d2a17f42fd849b094a0964210812903e21e62013c009002e0c9c1908329062a028c00e818b004e129c25b8df3084e0ad405981bb03d2) (ReplayFast.packedGroup 6 0xd1e2cf856a867b17e42fb8010866f0d1c6194333928e1adc35787d1155617aa18dc52719f50c3e3248dfc860f039c4d942f18b22122a005c4e509c6002a15dcdf31bf5097e01980351b81089e34082270d09057e22e850282271cec3bb850d1645041e733869d08021a7a042c45308ea18b201fc8c11236117c20a8b4e805f10a421683d10ae500560c084690a11004600881131add004e2e082b90ce500460058519059600443f189d514e6176434284bb0ac628fc6af4011802e0aec08386528017005c15d8c95020e044c6b786530fc6255c4ea87eb12f6004c00a8011007e1d2c042802f001606cc1658da104f63534318825714d2051c341855b097610ec0af85e71abe251c22886ad066611bc593414794a617941f3855c822f18cc3178b0b0cfe256a089c117002e0acc6fe8112822f005c15d8009002a004c008885f1bfd04263218a5a812b09e413d825704aa221a01cc1a1163d005e00a8013002204240098015002200fc01c8017164e16246af81ab08f6381c1c48d6f05d60c9c04a8795028e097c08b8eac84bf005400980110072002c2138c7f02f2361208bc49f085a2d1c73f4095802a004c0088017164e162401c803f08f6381c6b7838b080a041c6cf880d0d86270200bc015002600443d182f11b0a004400980150212357c01f809504be005c28c83390b060c3c6b782cb0366045c56087bb0e82360c4d18112822f142c28a8d2f022d0bc60098015002200fc04a825f002e14640848d5f192a042e3a4862f05e102560088013002a04246af810b1b0a32543f885190c7a004400980150212357c0858d85192a1fc428c857d01b60c3c01f8c99022e35bc04a85bb172e044a084c63f021105a6125816882f3131c0bc410b861e35bc00a8013002211fc1838d5f14de0044009801508fe0c1c1878d6f007232540858d7302250c3e004889b0022004c00a863b0212357c20a8107061e097c2c1879b08fe217c6c28313897a2d3a187cdf90a32004400980150a1a1e8c6fc85190022004c00a863b0212357c19c80091136105401c8749158236143d9810b170a1e12186c63d0afa3262182c1b30496036c70a8aff1b8104262388c30820f04246c280110026005422c8305060e357c0838d6f0c7637e470386a50f36298428c8b270b06325408981b306721f1452081a10a1a1ecc3dd8a290e2e14ec1b28e2c820f0044009801508b20c141838d5f02123614083827f02262c6464a41078212041c6c241098022004c00a8459060a0424183c63f1861060e165824b00d505160c988048213117c6af410788b2005400980110072002c0848107028a060a182c2bb060a119c5934305857611640098015002200fc0058863084a26c43218d6f166e0aea180c58319e61e940ff42ed889e115426e84d90d7235a400542c3885e0f3c5d8422f983a08bc10842c18c8a15ac70c8de0856b18fc58b424391de090c39d8809147d0a961ca85dd0b2d0a4e44c800911590a2e5d8842f065612e212dcd2116f108ae04a822b09762f9c06040d591f6094c06a422f88260184124422b812a09ac02a8021044208ac145822f124e24540c0825b0f3a27cc5d68aeb1261096e281850508d210145888908845f08ac135827f004208842be80090d4a0a4c117890b122e228c5d6891a845f15f431e8221004209ac13f822b052617d43528bd70b72189412d8a070a4e228c5d5856d045e05d46af425b991a096c48842938f36116435287ff0d86323410b428b812a09ac13f857d118a22e43528c8c84570254135827f004215f414588c500121a943cd85f51176116420a82930ff61ffc53386c3087a140419784050ade0844115862a852709ac13f8095118a088445e8021175a25a4460428b88be025401082210afa18f40c085030f3a27cc3cf8a6708be31140fc832f0ce23264136cc2b001208e204ac57d044200844cb8e410a52025440389f3127a14fc5d687c4812b265c16585290d06176449e809483af075c1454261917a30e47414187882a061a12dcbad121903561238915118a1a6447d40958a56151404a807d1be902b6255890a804308842be802118da1a943cd85f504fe323422c80090c9212cc25884ab156221a44198917113222ec467890b0086060406d80fb0dde1bcc37689f30ed6255c3c388af191e2a844c78d2309762f72010c0ad13be09fc25580d50042314448f890b117605e6165868508be202439d8a6704c1008625380ad096612c425580d5004218f4216842901920c845758e411d3e306c03c8eaf094100864ef827f0afa18f412e8021085a10a472080c902f22bac60d8eaf172905e6294825a8043247c48588bb08be008206ac4a7015a15f431e87e1176203247208c30815b02b4060c17904e102b62a884b1096611ec238847f08b209741658021112a219441788cd0d7a23f402180ad09e6132c06087510ff6158428d82411905030602181810de21cec3b480fb1b420dbc652833f01aa0bec62b40ad83021a146d4880880430b2c53784c71012203440786f10e76299c36186c10042317c13088b110a222dc6d0856119fe1b3455086e50d62269c060825701ba3334056426197ba1eda12dc3071a89096614e829702da35da123c2cb1d49090e6278ebd04f508e648b85bb1235088628f857d1a6225ac5f58062842f2c3c45c40178c7a)) (q (ReplayFast.packedGroup 6 0x8e42558a4b0342248c2df889d10da272c3fd872f1cc61e743a780250b1215f418982550606060464e801508d2069407981611a11151612e8009000514fe49085bb125114662558305049a0a1c20a8e3b14c5136e2be84db08fe1e6c00144db80060a0463642558c920ec449081b304a90e1e7038c2a84ab339423f8921113a20dc4368923070e28ac12a827f1d1e0ec4182857100b2099473b849d032e02dc61580090472324408e842f085a04bc1e784b8870f339412a87b30e72248471d827f174a0c142ec87611b061a941c3425599ca31c426d863b04a9136e6388a710d4a095673b8c2a837709540dd43d58776248c2e28d9c877717042dd8d8a86e724442dd890c862724142dd8900860b35944714303918216ec45e430193ae279a121c5010a060eec55941eb8142340a0e0ca530bca35ea0b5c5e513910156165813680430084413888d10ba090c46d8301116a232416e818102d61fec3ff88010de21b0c3608373181a090402a845908f6142428188ed081207ac0b0405591920c0445a824311b6015416e802102d620043608373048230343ff86c30ff61bc40c08047060a15e4413888d10ba1e6c47d82cf060623b40e08015111610241ea430394620ca418186191a650c164798301048601545ad8281106a0c0445a824311b60c143fd8827111a217468588ec860b090c46d802102d50c0602a88c90486236c23f8021104e223442e84a1084a23cc47d85790f35090e1158054828b1054189402180aa008425588f10012090c2388144848712ac478800911f6015401088db094e209c446885d09b610b20a2c8ef11f6236c413888d10ba11fc0b488b481bb25c43188b0a80ab232406e88f50b0601543528e070f3632342a288ed08fe23bc46d830511690156464853f11b6091c47d80dd0b0623d40d9830108f60514194805504fe33cc1c4824311ee0cbc28c855e8603232429f88db048e23ec47a81b301ba23b44d181c1116a090c02181810a32364c18080d3157a09ea2a2c0dd0b0623d44648c8d0a8623bc47689a3021622d229fc8f5119206cc29f4543832626ea29fc8fb104e223442e824702b90f8e291807881bf12ac06f40dd9192037400488f10c7623cc35284ab07c611fc53084a111b50f8e06e800911e212ac70388ed119223d445a81c10302010c06f88ef08e20f8c25d85030f3e1bc407d80fd01a602dc298c1ff085d0f8e5038a0d05d2034c1f187fa81bf12f45a58b0481bb14c447988c90a8623d40d988ef11f6131c413888d0e762c0c3c9853f1b42037c06e89491481150e47d85311ddd14fe47a81b311f6091c28d453191e623ec47a88c9036611c431f82470a3229041978d1908aa12ec069851b8c1e29a228cc7bb12f61d04405851384f6324c53445059556336c4b144ff998214e429b819b0631075e12986b10d5a1b6471481d689eb0cbc25d844e89e719f43de421f886a087a0c3c179030d0a9628a82a489df117c746412b824a0a62064c5ff160101e60648078823f047c03c4119823201e2092c12500f1030e0618078816304ac03c4017816201e2005c63b0016335c00b431388be0c4a10fc21f08822a6c06d88b687cf0afc50841c187ce23b2090c12100f104f669c81230ba207042d284a51a72048c6b4875d027a00420e0c5210382220a09ec5210012204c2e78d15168d025e0088601012d04d609a813d02bd13a606584b7085900e6125850d007113960d98e2c89c31c946e344cf8a1a06cc33a87fb10021ea458186c114ee2c2c52082f505e60fa40bf8d0682bb05746c143998a1a133c62c880904aa095c39d8b0304f60e6452044978496125a26fcb0712e1136e05b8182892f068424b44c588fe24d2250c2b304962d0224cc1750531125e09b82b317e5125654c8183094e3362196c1750659124e6f98429085a388c193857288ef11ec1c1444b859623aa224c8eb020330ac4a740198032129474f8e0e80330064040810088730d3454541058ace28e4082843785c20042215c5830f35109612581768827138c2fd8b64880318143038010825b2eac0968175020e06aa1fac92311c623cc45e892705420b144d643e788d222d21f1c6f101f50f864878e0512210f7e319862f082a23fc46788bb0eca24621edc915082a247a1eac1eb128d0f46040807f0c1902d605a8078879b331447143bd802206ac2fe898e876b05d434e4113973e1cbc0898dda87670f8c0ed871f0ee601c426983b4876323542dd88d0874f237c62984c7001223aa1d0c97d1cc90e561248626818b031403c4391880206aa1c3c2bd0dad0e1629085c918dd0e0e2c4866c830f247c22f8186817f03ec07e809b017d0e062f885f300210dfe31e8c6286331ab418c86ae86fb094c31a8c4e85d71804603408585d62bac04242eb84e235a40f682970d720b7c31f80b108e2305c5068b2918350216135863f06fe07bc13886390a5a01e476880b105320bac0088175010a01ea175c63f01020df4175437f8c7e0a5c14e836702da1ae4008837d89c62b3c331845286f31a6c34e8bb902ea00421b5c43d088612f443b4189894e06246204367853a0a5c0b682ea86cb331c62e435d85c20b7c008435189ca0042063c0c700f10d2e4d186b90c72129414e85ad029d0d1e290837c80fb149c1e38da3068d01ee0ba8b7e80f301e403e807b0021) (q (ReplayFast.packedGroup 6 0x18fc1d881b3033e0a2410582b702d6227c404873b160609ec2af80d3138505ae53a854702d61abc3bd803b04da009443a89231aae179c2f287551b3a102c40684cd1a090a261368a750a8e35e443a88a5099e248a0cfc66f09e2067a0bec06d19ca00ec1898e07185603c40c0817d0512130411c84bb08f618fc6aa428980760c4c0368ce51c0e30ac3d085030cde0b2c0cfcadf14d105f60368ce500760c4c7038c2b02f20dca036c06d08d605f403640d9882a134406c844080db01b4181416b8a8e0194033806907a9027617c823f0c5101b6012864d0fca27cc0b58c2b001208e401d83131c7629d42a384ab014a2a641748373060a01b470e8e1b1ad20f3c0a184b880db190c09a806d013a00420bec16b1856002411c84ab1466130c0b58c2b001208e4255817d007629d42a381811466193c25f87ed0fde0f5436186c100ce14245b782d682fb05ac615800904720adc2578dfe82d709b432687e313aa043c3f289f30a8e072c5f7817c82a30adc2598dfe807700ec672846702a230ac01d8ce50c961f8c4ea8bef04da054461587e313aa043c0128e3b0fd625ec0b587e513e6151c0becc7b07a90546004823906b6009401d8ce51c7629d42a384670956192c3f387e5014a0c144f983730cea190c15b81510606387470d8b6702bf0f3c6d341518076339401284670c961fb43618a250fd625ec255826d1c76151c0c080151466101c25d84c307aa0d8c2ad82250aad043e2f38ae4807705441b9847102be08e40a883730c7e09b41d884ab007618cc0cf82b702fa30ac00580210cc20afc0878cf082fb0b2c6ae8674807705441b9815f04720a24255826d076206cc18180251c760cf418382b702fa00ec0058c2b05960d366d98674833f0a2418183b10086057c11c815106e609b4319841b083a067c615800b07ce00820cfc26d076206cc01285471cee35342dd873d10ea22944fe819f03990cf613683b103660a24181815f047205441b980251c76151c18389230b8a00ec0058c2b01260b2c2f385e51b3a134c06b851a8077008401d837c860f00941d8815f047205441b9863f04da38ec53a85bb10da227473b8c2b0016008461f86610546094c18f873b09ea0752005c6a50786104c00542898512268c182428984da009412a815106e611e471d8289062a14d402c842f0e620ec405b89fd13520d8427242898566009412a8e3b13b206841d8415f801230ac1368289039629d42a382cb02be227c341875110ea22942f385a10ea90a26404815f801230ac1658b030e7609b40a88373004a11c431f8e3b076206cc56089db04f5054613680251c760ce40af8239051220245818150851300245378c2a82bf09b419c80251c76116c4d0878d12f6054656083b0814b12f425587e50fc61fb44f987870d8619d410580a4826b138c1a840a58f06117420a8441026a057c6a78785091a05440528aa10512384a160c4af17e909b629f8025804a17d461585d905961a0c13683051ae60ec2136c0e704563392012c0e719ca15f431e8025185609b4181817906e611c4336822b05010ab605880b484db039c672802518560b2c2be863d14ca0ec413f8305000635cc0108a6f1b3e1a141b98239097610e468c8e410162053a10ec47f146103ce140837e804b039c672857d0c7a16e43528623020a0084012830513d603cc18141058d4a18f408283f306f103ce0738ce50afa0bfc07940e78a8e0c1c32987e313aa255c10e80e704da30ac1658a6f17de29a45f28683141e0dcc25d83d50c8a0854112801104f60d3c5c9426d843a0a1c18386530fda1b0c3f187870fca1e0c4f98547001208e425586751a9e082c15b826d06e612f420a881d0a061234536836484db002418386530fca27cc11c84ab0cea0adc10e864101ce0cf43f786c10a8e09b425d84bf09861a8c1ea82bd055a060417b824107610ab6004823904da0c1c255821d01ce0cf43f383050c8212ec6018563069e1a6c18182c10afe18745fd84f71c3509b610e8009060e08e425586530fca27cc33a82b701ce0cf43f686c30fc6255c4ea87830a8e1404281840502f60bbc13680110a320f5c1a7840307aa0e3c24583b10c661c2a136c547042a35a41ea810d07b2123a10ec3070ca61f8c4ea87e513e60ba415684ab04d9039e18383e506e6087418180e70c8a020432987e313aa156461584db14d208e425d89e3069a02ca10ec30707ca0dcc0a686530fde1b043f686c30fc627542a381c9030215a42ac8c2b059628bc5f282f70d0608741ea45598bea25da1f2c6530fc627543f2878313e629bc6158009047212ac25e841505d2123417083e4860f11ac22e84670ab20c0c1b98313060e0cf226dc4c109561f8c3f68a1513aa1b0c5e38cb709b51566235845d08ce0c0c1b9803d06250ab62b4825305aa154432787e50fc627cc4ab8bf10559153e19e8645087202c42958a7d151d136e2a38bef09b50ab650786850a8e13341ea804b055a15642a7456991ee15662dd88f28a9f21d454b45478b8616fc491454587fa0fdc24d45198976004427186851855136e11383d486030c0432643f5882a12ac549843c834b137426c8010804b151411c83b1049a0aa42558a4b0342272c3fd872f004a069412e84da834b09741438ddb04aa0fd4352851901e732341b940258762093415482870a8a) (ReplayFast.packedGroup 6 0xe64628187122900b602b88eb045600e446c802d118a0b5c4844057805a23144848039122a02bc0a3803b00ad051e01688c5121200e448a81470b72015e46c804308b6253c3fd86f100ad051e46c802d118a242401c818f194624b2075c5c91a4902be1c288d9005a23144848043115a211c43e8927034202bc3d687150e6620b40e68831035203ac58d892d0c7a15f418d40eb8b86171436682b31a1a016c35840af921200e448a88d9005a231407580af0086116c512876d0f020dbc0a384fb03d203ea0a3c90900722454075802d028e2312075c32f06720c3449640af91b2249c0d0802d118a242401c891508b622b4423887d03020acc68587b50ea21e7c3fd85b90b86171455a8c0d146a2fdc54c8aa10d5e08fc10d84a718821b5437e814d0a0e10a41c0840502ca189a02bc0db06bd00b646c847f134623ac16980570a6607c43fd82b3158624c433985b90942129c62087af085a10a406188930059015e4d188eb11b200e423f8909124e160c057893100ae1524285851f0a46149449680c3036610b456684a716ea1eca02bc24b122a116c456884710fa16e4510894f025e13a43fd87ff123e31441ed872f0e76299c66586c319fe0abc6b5851d0952015a057c385124d00e601c80af134623ac0a982b3124e07c43fd8ac316f624c201cc0af134623ac46c8479121224b407589270342143401c40eb815e268c46c892d036623ac21a80eb094e06246c68bb101ff03fc0ff40eb84962bf454c80b70ff635f439d82ea815f11c40cc820b01d610bc43780af01ce160c6ad40eb841603ac0b982131761082e0cc847116aa0884140417383320cac19280eb08e218fc2138e6f0cda0a041108beb125a0d4c0ff828b14460ff41a540eb833211c431f84551a3205cc6ee842f06562ec40758e6f0cda1c34140419988e218fc10581991a3211540b98ddd0585066610588d9124e23142388909008611a41978305060610bc05b8181094203f447586f304560662181c32f121223142348315079e0db45d8876f016e0c0a182c32f1212231423484a71b1a2ec418a80b706da1dbc181c6f714a1082e1058303094e26fc6c6420b88e218fc68c845502e6082a181c32f06060a04238863f13be27c459680ae8607249c115892d09d6288c3d989f3010a2eb449842d7831e24b201cc2b30072276438787b309ca0d84275418f922a118c0c7891501b60ce40d98bc5170e1e44318874105ad0c062d885b507f60eba176c2ed094e33aa176cc7715f90bae5f181fe85d301e413842d7909a2452144c32f05d9057e2388bb102be10ba11bc28113e108c643888a110760b2c24b42258bda16c20eec1d11ad2127c25183f9002107460948974837b0ae439a8d1e831702f400281dc82ab0ce40a3c463188904e65a38ded074a172c25a84a30f5e02c2073c52507c50366192854c81af0e843304095918e0a24474807311ca06cc45988891046216432687e50fd61f8c3f7897b13aa255c360866111b60254470800911d6112c16b8c7d028e043c6898be50ac209ec2ec8a6901ae12ec199834711c502563f1878712ae23a40d988891046039c46f846501b6105455c80d90129039e474818b11d21fac4bd87e312ae039c06981b3027209d4318855b065e115c321830111d504e615e844b0c861a8c2ec8e6500ee239a073c1b304f609e415e844b0c62190c0c58bd5161501ce14488e900e619343f189d501ce367c47540e7851223a432687ef0d822bdc459828911d201cc46381390c9a055446f818b037a034c23580e6837b2bd432285f512ee00441a7845681cf23a40aa88df03161fb451287e513e6039c57a86450bfe149c5048977057a004413d81a905d5062e25d84ab1465039e073834911ba010c1af40e78bea191447480a301ce2f5a0aac7e30f0e07e209cc289192e23a2039c28911d222cc46388e100e6119452b88b301b623a4232800911d60b5c2ec844b1112208c42c87b71b4209ec31982570352089432687e313aa1e1c50284d70886251c19786ad0ade0cc40c588dc80e7237c322828911d2238400488eb05ae112c459807312ce116446f85d911d2238400488eb0aa2231c444882310b2239c2f185e1037a23740218b730fd61f8c3f687ef13fa1dac4ea8a250d821a140e881550a2e1adc3b18181067e03f417a8409027106f60048cc30692062c295856f000606f446d807f046208dc2a7829e80e7238446f8645051223a4463800911d60b5c2ec844b11660ba446e8cc30692062c2958529089e11542b7800301d2136435c80730532236a174c8e111be191400488eb00862dcc23687e30fda27545128685097632d4229428985020ba4181828911bd0c0e63688b302f223aa174c28111660ba423d83830c7618fc475817911bd0ba6463828111ca06cc45988dd0216237c31f8471015e07fc336866b01a6185c352816511d6112c470860f1b3d0b5e33e844b0cad0a26140847113bd09560d987930731082e6ee80eb005a10ba100c16b100d067e2fd817d886e159a0b5ca2913e614dc3388315040101b648088cb0f6a237201dc06d004b339401d8c2b004a05ac18182550b76229443a8a75059605f41828497076105f60368ce502d6268c181403b80da339401d8e07062505ae01d831300da33941c3817d00da339401d831304da0b2c0c0845f06e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2341c085d90c7e18f431d802d1be631ac1d284f70b5602bc031836905ca032c6b684bb004200045a188df11ba239408d8808811b03ec31f863702aa05946f9817701aa126c2d782bb011a22aa0bbc63701f6059461b863b02aa008427b82e50005059631b85cd0ff216c4680820d0c522e9c31341558c6e06443d8883902ca30da07dc0fb0c7e18f431d890f122224344c08155097613543d9830a82ab18f431f890f0c7600b41f081b3119904e60bc88b682372c0c5338155064622f207dc63b007600b426380fb0042046c2538c8a823700ec31d802d098e18f431f8a6910122e4418a81dd086210a432e847f1c9d03ee31d803b005a131c61d40cd9c7a01e2057c431085a11ec27b408d8036359a044c583133901a631d863712ca0d9a033c04b001e20bc46f8425119900de025800f11c615c441b817711a100d6472823111a500ce3148e01049100c612988f8801f003c43c803104be216404680668063003c64b8878801f003c3c3808910ca00cc01b803110fa00244348415097a111a018c00f0f0e255c0448865006a00cc01b84c717d2111a007c6ed0fea003c430808910ca01a44388035006600c4428848110b2092c13c873b101202bc537887c815f00245358868806300c4019818108be03ea007c08910ca01a44388031006600dc22d800f10fa00243528869043a105425e8851087e1e4437b835e801f0224432845b006600dc263844514ce003a044c855011221b40348871045621643da8b7b04d90226034815310e101a604480690a2a143443a838510d901a653f87bb0e8201a44328089006a00cc13c827b04a60084165800b10f90236018803308d606045e6864e811321e401a80330c9a1fac3f1897b0111022e59486390a5a0ba2044c9571bd629fa034c06910d2105401a8033006e12f422387890f1a1e0c4bd8a410ab61574436850b0a2a176443a85c90b5e12ac6c34069806600dc004887d00d221e422e84c7179101a6004887d006a00dc034878d0f22299c4bd87411012157c43a8a3f057a002443e8035006632ac09c802080d3002443e84c7006600dc223863310fa00d40198a69059609f2033ca7910a101962928523015d017e0f781e7024a046c1d18062809f01fc1b340018042254400088068097012c442404d823e018a025c06500ce0134034804b009e022c51d808d0112017c06688a913fa2c32066c06500ce0134034804b009e022c51d80cd1592349c15182bd111a0b2c456863b00161a9434f869d0eba0e42066c7510e220194033804d00d2012c027808b14760234044805e811f0c84214408b809a01a40278067009601940458d9d019a22240c6808f113906360d08bbd147a32f2047c57714f606344548b0d062a0634454876b011e0ca4448408f8112023c2338370839b147c4cb418d81160334444804d00d2013c033804b00ca36740e682b3031a2b220e6c06900ce0194027804b0b720eec0a2c51f16d90336187822b1151022e0468aeb11520224066864d0fd627f40e781a90636022c32088ac81fb12ac0a2408b811a022c32680fd0fdd06662d88625027e08a412440fd8d820b2c17b40cd819a15f445440cd8c9a1fac4fe857703ee09c42bb81f701fa073444a80cd110211b444889b3040a253207ec0b70112022c32887ed144a03f40cc41cd88ca066606688808317149c6a540298052140a0b9c173095e12b436841738cea19c415b85c30da1059609181dc8123024454140998a423082048c18b001200040b98a2b13e60aa412680910cea16e41df84a710f6312c0b2883317ee026408e85c10dca1c1455089ab04ca328c48c849d014302dc4c180a1062a0ca421680bd11fe11640788ced09061fac21a876b0dbe001c41281a6813327cc004816517ee0aa433a818b10f6246c0cc8521106627cc154867501220efc2dc81730e8a28ac12689ab04ca160410480a106560c9455083010df202620ccc18b001227cc154867502ca2fdc4198091077e05cc515824d0f0a06f43e4418b801200040b98745145627cc154824d02ca2474419884117ee024433a8d1d15860efc35786d10d9a1c8c38f86e504ca062c3268a131c2103ae31d86a51c0e281c2f7869d057a05d415381d30b6603441fc8d8d0779000600080eb13e62a640e6819908e211fc05681e185fe22ea0efc56d065907362558b74833328ac4f982a9049a099435d8674831f02dc21641898a4e08920b9c16500020a4a0b2c9f31051051e058829c81d7002401640e3805a24ca06dc0e50169035663581ab0935030629080ea815f030c21740578be616c40f08c3680831e4c2f382cd178500e62c389ec805b00b401c804111d60ca45f58a211765010601c82ed005900e6016803911d6015c23d85890566249c496850d11b2068402c89d90e620c544fe897b09ca13ac020832f0711015e01c88eb11b2249c0d08aeb08921fec39780588073030449689a3144600b4493892d0a1a23640d980391346011c23a863f010a00ec02b816b18821ecc144855a80af11d4493850d00763b2c2c4816b062a1ecc49f83888073268c48a88d9125a06cc0168047118a117c0c080db007211ec06a8057080a104420780af057a09ec39f8a250d8613bc35d8508815f2d1c14b82990926077c094801080af162423d83590716020c68a854507fe2ff41b380e31be5) (ReplayFast.packedGroup 6 0x36340d58bb0803b00e400e86a50059007601f8833119e0b2c0b4822111c235cc0ae86830352176400e4169923205a40ef88ce82c301a40b04169830e08840b488e0830f061c45d41e9859606cc0ae4187923219f41658187121611c446781b3007e07a439d8b0304f6034c52d845512360cbc2af41e9807e202444f821882d322ec165803f1066092c0b4890b08e235740f441e1934622ea01cc1e1117600e436e81871215086652d891a840705e448541e183c2131448c41e1919e00e401681df859620cc0d9815d1346238201cc5830072323448540398072067c0ef81e0833f00fc01083c3033e1a6a0efc58308fe1e6a01cc03f0072147c2bc81df13f100e648c803f0b06080c01c813509c617f45f0822d1839080e2c1879b0a8623fc46781ff9216042c23f88ba83f71e0c3c441f798f222fa0abc157043e116c45b41ab83f607fa0d2cb431926291a0cecbb11b1a02dc64381fe83272c4c5b341758d4a263c11783f30421059e0d9803f12e2353415e8bdb0059058e01f898682af117c10f414f9db208da09ec0830bf60e52095c0e704dd02ce03c842c815f02bc46f407f807e06ac008823b0acd013e45f80fd1231006e2c28cd48033067415c83dc801b211c41d85db107d000600481290032013c09e8001053205d40b8849f094a053c253831104e218e4211803f08a200ec09589330096322a000c129093204a40068001009e2784252400d801204f400c804f003604a403f86a70166069424f8621029e129c0ab864507a2003414e8bf9041a18920abc07f034a00244f1844f01a611640ab864f0fca27cc040415791d22b845d0413d809e31341d68c6b1be6079c6a440b38012006409480b3053205d424f84a702572cc404040b39266012c6728ae10aa61cb2040c03b0ce1013e0948009010202cc31081e7009d02ce0ba8460810302043ae80b280932b0c49240198092006423040f7930e04aa024c0010252012452d8d43053101260948299000204a40408175093e058c35080b2803305d400c80f7032600340ba8129003203dc217849f1bfa05c40b3815302ae150402440f7825205c410c8d43064a04f41ce80b4809310840ab8482803304a40ba849f1bfa108c2138193001a15ec00c8049050603da00cc129093e109c21184b71096058c00c41938102152c57685230165053605884a2822b37b40f38146812700c43ad406f8b8216fc02b404b922638e425e8009123900fe025863b005a18f41658a6f1012201c5338b0313e601bc01f84ab1532208c4728b0511ba064c47181f7118d00fe037803f08fe18ec000802d1066238454c86bb030501be4d1803f8c76012c00081870c7618fc025800118a200b431e8637117622fc40d8415059629bc25589b7100e04e44f987830326123424588bd071e14346478bad1b56316461a8675007e16e42e18257056e16bc02b83810df2053408a404b8c76000431f8c51005a18f4417890b121e02b41658a69100e203440789f30d861b0412488b9042e0604617846905ee0bd420288fd047e080c15b81930b122434338804b0b8616e439480690c4e1dec2ec840b012601ba124c63f0c7600040568c51005a29a440389f31532268c46f424392322a6c47f4229827223f2112c2b119bd082e08d805682e7035402b4035806a2482025c04b02e5015602587c8801f003c0258054840b003c025824283ef012c12a41d7801e012c0eb41f58096003c27f41f18096003c28241ef8096003c24b415d801e012c0ae41e9801e012c24a41e5801e012c1d941e38096003c18c4183801e012c0c1406b801e012c03541698096003c0b4411d809604720eec00f134d075600786b2803f003c025801e83a7003c025878e83a3012c0078e28826f012c0078136839f003c0258516832b003c6484161801e05820c8c04b1a2d0636007804b18b505de007804b0df9059600786ac82ab012c00781d48243003c358411b801e1aa2081c00f0096251a07dc00f00961b6206ac04b001e1b52066c00f00961ada038c00f009601c2065c04b0d69030602586d080a7012c029408d80961b32034c04b0d5d015e0258aa0805f012c00786ca800318f431b800108f600bc034808d0182129c214842d0642033c03c80631802079402b8e3c818318f431f8001011a18ec0168193134600bc060890f121a22e44668c690196024a060c63d0002023431d802d0326268c01780c1117a22fc45884c7012630d4065c5d902aa0082060c63b02f200b2057c179116502360468df3005e18ec001802103ce18dc12c87b0811b00bc31d8003004205540e8838080d312d450d402f800218f431f81930c7600b401784a7007626d45348e4514de3b12017c47b092610a42168e2306422e5400b81e300d10006000802f0baa040c000402f800218dc6928001011a00bc31f8df30b7202bc711832b064a018c090812301822b7406a40c18c7600b401082d5173e043431e8637010607d40ca81a91c2e24dc58440af800237cc31b84290cb2152a017cdf3020600bc2518e23078e3892017cdf3005e1974135408d8182000631f863d0c7618dc07d808d0be20d5c00085cd015e03547198ac50042000c1388427102201e2057c0fb011a0e042d58dad01f602342d584f7075a17cc31d8021015e10bc001863d0c6e0332057c63b0cba09ac001400181f6)) (q (ReplayFast.packedGroup 6 0x12cc15987f71066061c02c82bd041201dc046805300ae015432187750a1a066c29a81211215016e005891d0aa2119c1ad8833097604d4485824319fe0ce431786330832156c131805b0412082a04bc00b123a119c32787e5145616e450a891b0566026c478891f1066246432080c90c060e3c1258059030e050410482bd058e0304034807702061f3c25d8135080e242c19a85e907d9010648d809b11e223fc07087e513e6253c2dc8b150bde010448c86410a4e15fc19b8603012e15ac17083430431010607087e513e62fdc4198a990962245c68e808d0ebe28ac5148041119d04860ee81d7157e09440904041922e23fc0d089c700820c7423781aa814303843f289f3153220cc5fb894f0b82047438286e500de0acc1108919045e129c51587e30a2a245c159800b123a092c1ee8bd901421d6a117cac313ea0382110c58d0442245c11c87b5119d08862bb851f0566002c48e81c711fe119c5a287f6843f087c2658102843f1f943f189f313aa00bc340421997a20a6414b812503da226a0dcc1dd0e0105be005891d08ce02144a688fe816705bc4b7408f811e02ca0aec2b302ba092c0dc405f84962fc2026c1ed03ce017c008839f07520132101c5c300d107fe0ef88e083c30b2408141df801637f204dc28701350386005864d1239026e47881df0016247421a864d11e20a8412687e50fc61fbc51589570d8226ac1328bed057e2eec568805105e632740e1802b0136038412287270dd5077e005891d05420afc4858a550fca1f8c3f78a2b12ae1b044d58bbb05e6070c46741ab8016247448b882d11fe144429d82fb1216105c22c847d0355075e3f187870fd625ec4dc833b07361b3a0dbc92d001224620d8c7fb0fea1cec4ea86851bc506ae32787e30f0e0daa0d4c7e50f0627cc2558bd705e202920cfc03f100a11ec140863901ce33d2045c47d011505563bb81548223210c47482a90cf21fec3fa87770e86106c20e828d054e04440ec81d6831f190c2098bb9002204d466b4189836e0b1c13a41418fde1b043f189570592050417a41178fc627541658a0f14d21fac4bd810f0312256c08b80fb0c62095c3748273087603820c4c1b30c9a256413d418784961f9451582650fde1b043f1895700a22ab4606808d0136334a0bbc2cb02ee362453441779012203c50a86c10c9e13f417a413b82760624495413b830e24841df864d0fde1b043f187870fca28ac51481a1094e20ec15985c504c6347c1348633049e094429d80b702760c540f1808d08661b940908459017a0c5c17d890308de243c6068ab5087a09040bb4189924212ac0058009046224b20c3c7b51241060e490803f14e209fc46984a111c905f62538b32808b168402281b082bf11bc6684147802213b422986b91ad104fe25885bf0ce104560c7818281df373c0774107813609da07ac5b1190a18a2075c6a5007e041c1da83bc81af0f9c45840278d4a00fc5dc8413026a05f2011c07500461a946284023804600841298009005a057c001822b1c86198439c89f30e8a0b1425d80268047002401680d701d6390c11583a7005a00fc0af8b9b04960acc1658e45007607bc0118d6281d7002401682cb007e035c0a380010976176c44f880709aa39144c380eb134618e4076852301ce0ab2075c3a71ae6057a06bc0010976351c1c08c9f022901d601f84bb01ae051c5038c5100ea03ac010407581ae051c25d8a0718a200b414382c500ea094c2ec89f7100e27cc3a2802680eb057c25d80d7028e281c151802d01ea00fc03a8e430fe6198411f8739030e189203ac2870a4e0c6c09f81a9102a01d40c48739030f16e470140d7807e12ec0c38c5100fe00840af8be70d36042c2ec81b301ad01fe01f807e830f057c004802d0596061c1d3822b1cea390a0c3c009005a0b2c0af80f5007e09746b9889f1c8619a410e828082cf28dc3f487fb090e1dda085c10b121d057e08588cc828f2444085c4c7097a00b4004800a81eb042c01684c718a200fc25d857d0b0603d448680eb1d89042e25d8009001612f4255810b004215f42c18a07121e233404087fb0e761982085c03f097601fe34f869b05c217ec03f40eb8002351c594838103ce327c0a3408588ba0212045c32900ca2a22042c64910b624e422c808514f2215a042c085119a24340d082b307b9021619480650b0a2872020c2b304d2347c05b853b062a1f0200ec03f0115002e467801d122e002c470804104721ed2020c8cf0016238400e891703420104352803f0bde281c042802117720de41f98211049601642be872b1232255c0b340858342210452287b50e56129c2dc874301d5002e04280210016162447f801d122e08ac48c850d00821a944678079063e22ec19c82b512150216005858911fe08ac48c80410d4a233c01f82871772067c09a890b021607fc53088ba801708ac48c80410d4a233c01f864913d6199c45d80790042002c0ff8ab080f31d640e44041805a02140f0802d003a245c115891900f20084467883318f213e40208c690996133425884b302e501e60168079010b238400e8917119e20cc16581ee80f300b4115891902be246c01f807908ee09fc0428203117501e6016822b1232057c48d807903c1057e467801d184a245a03cc01d005a00fc60b8639165201e40bc815f121505a601f86388073) (q (ReplayFast.packedGroup 6 0x3401b80330c9200ec01180171d8a233407187b50012001470388df015a028447e89a30f3a22e42348216802f00340118033000214cc01d80371676005c00f802d14de13cc645880908f6129c3d48ce8803f003401180330a6600ec01b8009000a381c20a806d0142268c3c48156802f00cc0008017004e0024002801f0a660382013c017067200041ad8033006e2cec006802d059629bc45388091606159200bc033006e24a400085bb001a243c0858017005a0b2c3968179056622fc4d188e4802f003401b890f000214cc00480050d4a013c25581828003003401b86490002038c00480171242243c215847f009d005e324800101c60024002800d0066381c00b890d00762404050801f8f122c1200bc6490002038c35285830786003403f8e0702ea02cc1c84001859600d44048807101e1cbc39d8b0313e61b040398001002e092c54c82b31ae6360c3cb805900a20574253899f036a007c0d3811503721af200bc033007616e4165800d006e239446f80af0116231c50f8970800301cc019803b1346067c01980730076268c006803f002e08a40008035101200dc03980330076268c0068005004e0226027890e804f2c0c0198a670cfa00345828981004d01ce01980371cee00d440389f3129e01cc4048b03004e2c0c39d82cb006e239406e88c6804f00dc00680331346067c18581790272009c52f88be80e719f40068037006600fc3b08d13002e268c05080050003000431c898701da148c1564035801a008c53440279346230200bc0cf01ce0222006c0370066005c013802d1cee00cc013802d006e01cc74380c3125217842f182cb002e00d40068471007638ec01f816b0e721d3c40389e51b42158453482570976283468c80d304f6029c3d587fd0ce2129c5d88d8d1b32033c1098ddf0d720c9c04782e7046a018a053c5390a6e070c17b8d53051e029a061c033004e00b401b80731d0e005c01d8e3b03660b2c0b58739100e144a039c033002e00ec01b8027005a38ec16582010d05005e00b852302d1005e01f8987002e3b4413880171da211c421780e5007e053a00bc01708e200dc01f8a0d08aa02d41fe80c3033e0d4a00bc471006e058c00b8ee700ee14c201bc0370b72051401b8033007500de0e68037000a01cc294899680e7000401f80c91c8201cc602801080e7020c31c8529016238ba033c21d01e500de07c84ab0ce21fec064802d0afa08ac019803f050201cc01b89f10496036403340f9895619c43fa89d50afa11fc3cd8d9f0059038601d80a081b3299c20a81f90eee143c46040c98afa17d435283c3020a0842053c1e3020500ce0538033007e1e9a053c0330532029c01f803317a218e429385ad182e03240f681e7023e005c09280630022036407c83cf079610bc23d80e081f300fc0198bd10c72149c60b8017014e079c08f806301b207b409280110b5a0324216843108f60f24070c3550806139c35286d6819307b40f380011a8e37cc00883f9182e0532053c03317a200fc0538c17002e0a7a053c0c9014e0f4c1e285b2814f00cc064829b014d032601f842d086211ec52d80d0814f00cc5ff8062806700cc14a803f182e029c0588017023e05b40648c010b6603841d78309078a10c2070cd1507f2263a053c03f165100ce5d1803f182e029c35280a705c20b7c00880e1007e18e434d83f3053a079c2d18032814f345401f801d014e0af407c810708e20b9c0a34107800a00b401181b109562a6405740f9818602d40b8820e81c300fc31c85a90539036623882c2819310046bb40a78002002410740a193e62f5a04fc52d0b46047c14e409b82f60b3c17a4087804223e202fc3970726082a022c7190ee2076c17e859a80830acc3f3864f0fee12cc25887e3142a17044ea813700d22fbc166821e8017172429085b1151216bc6808e20800f14bc6df40058082077c47080e10fc6255c043804101c21f8c4ea8a6900be246404f804103be238407087e313aa2fbc08781cb02061f94263800b000a001c20f8d1a80170104263800b123a017c48c809f0a1a077c47080e10fc627545f7810f0396040c06a809b0fde1b044ab87eb12f61f945158a291066011405082250d06015c2aa83b9076e092c5568273014e0632050c2cb0081011628689a5008a068c128867f13a2059417d8a42813f010407087e313aa29cc020809f098e077c47080e10fc627545f7805f1232043c0e580fb0dd2035439087010fde1b044ab87e5145619fc1258087155a25c402881b5048a069c17b826703021d3204fc0e10fc62754534804080bf0104165804103be238407087e313aa1a1425d8a3f1216283c3f786c1044a026c5f787ed0d86255c3f5876b0fca28ac419824b00be2ab402880d501a6015c04f88bb030219144a6845711fe0cbc20480f90a11027e02081df11c203843f189570fca092c55689d5147e242c3418a0f17de03c40c680a70f0a142c5c7409b81c21f8c4ea8041013624646ca816e8137002c48e846b008203843f189d517de045c4674097813e041a03bc46f19e9010602081fe80b7148c06c40418016247448f82b30142010423387e70fee12cc25880970016247402084670c9e1f8c3c387eb12f61f9451582b30fee1f9c25884b31236026c4788077179e016a03bc91b0016247402084670c9e1f9451587e70962) (ReplayFast.packedGroup 6 0x2a61d28004814f12f41fa40a58a7a07d204fc9dd00a102666888036812b2b9c027409381162372000c00119b9023e000811080970004025404980020122044c0010125020e0008cb880ff00040ac407d80022b8203dc0010aa501e60008e6880eb000442b407380023052036c00110b5019e000828480c3000446b40518002210a027c001125d013600086a6807f000448340398002244a01bc00111d100d600088c280670004495403180022492013cbef044e0352011c48b0922056c0544009800200c44b480230012000c013892511ae23a462584a0804f002400280850c961f945148713006e1f944f98bd70cea2a6474788df05a2009a018c03300622b6c32185ef00621a8c25d803312d2008c0048005042a12ac01c8b710c9a2ccc01a882711e623d446487ed0b8a06cc3618bbf1c560fa410240398002274a01acb710c9a2ccc4de882711e623d44648dff0fda17142e1835b03660adc3618069177e38ac1f481d2806300040198083006217bc4b4802300120b7c738822d1d2614b418483af078a0f043138cf90b1500ce000864312d2008c2f781350d4600cc01a801102e200e41bb858a8073190c2f781350d4600cc01a801102e200c400480391b4601841e083948073190c2f786a306ba25a401885af0b6636f4316820d06ea189a01ac00112d200c401185ef068a0fdc1f8858b0b66189c106813c8067000432185ef026a1a8c15e8031006600e4003897706ba115c06980350a5a3b9c76880e5030a2c9404a803f0b66100c0f3840d00c6052c2538ba0807f2d4c01ac0310bde16bc3d880348073190c2f781350d4601ec171403587de04f2019c969004600042c5813508de2da2018c0090b9a00d401886410066185c03e831b102a2662018c0350b72008c0048005007200c4042803e80630004492892b1896244c018850d082a2d8201ccb67180214bc29680c70bde190c01c869d057a1a6c25d80350a5e14b42e585b900460024002804d01ca1134027842d10e6129c18a8051146622fa028c05110fe2df457440518c120982027c00111f22844461404d8bde168c296852f1802008c05a8143086210b423780d0807317bc60080350a5e14b402686430072138c4ae404d81d2046406380b48073186c01a8c01004617bc0008009000a16e45eb88010d821fec39787f50a5a14bc285812f009a249447c8093189600e43f481c9018a043406d88c2809b002400285b917ae1fec50a864b002214b429786430b721164026869108a603946ee817d085901362d1852f037e08f201ac03516ce3004297809e806b00d404285b90012001401fc64b01421f9201ac0011802008c492803f006a142c2868b6b125500fe0048005082a2d64594809f0c7100e6000841b083a18cc421855311d2128402c81d50336068c0c0819509c100d600085b90012312c2e38b608067190401a40278b860292011ca5b004617bc2e48027000e14842d7804d00161a2c14c40278bde14842e485af0212009c1c78033010a0024002864b0fca27cc3c18037091610544ff88ee806f002425580048067021400480050c961f944f984ab13fe3152013c109004d00b6159834d19622cba013c5210bde17242d78a890002241c1c78009000a244c0258415004e24ac6ec81fb000200240028913082a012c625848a804f1904051857701dd008e2e48098804300ec5eb401f800224bc49285531dc1005e2d8804d0b5d003606687d0800737f4000c00300021a9400680668007005c000c00d0002000c01040179c0e005c238847f001a00ca00bc009000a12ac703800d00020b74215801f002e00ec33c87fb0e76044c20a8d7e801b268c006401d80120012006c01d0456007c0138009011208ac00e801f000200840138009000a12ac011800d07be055c5058788804f08ac00e801f004d00760cf8037003a08ac0008021007e0024016847b0076091c01c82531c06279201bc22b1c0e00da01cce07004f008c01340378002091c016802104a6001426081f714d2137c06b4027805a00041238d75004d00d6451812c806700240028001004200cc085890f1206239445f845b030212ac68440338066237c47e88b908d20604004800100421a9405680751a1100ce0048005097a00cc22d8339006a0fd44594035801200140c0845b01bd00ce25e80010042237445b82a108be06042558b2e803f00cc238842b003d00ce00080210066268c01a88bf120611a401b83e7036d00de0c08001004227146348751094e1bc40ce4035886a003400f4033886a000401988e5001a214a019c001004200cc4f786a5000500ce00080210122201c39c84350c920a0401981a5094e038c00686a50305009e000802104a636045238cad1afd007e0008021005a007c4d18002803f0004010825308e20b5401f89e513e600e4253800113fe0082006c017001a009c00f403388e210b46c680ff0071009e2388001004200240028253085638ec01d88d5103e232c46882bf05460f9c06b84ab13fe0d340b38ee10fd2268c0aa87fb02fe0c5c05588c70e5e075200fc8cd001b003400bc001007e281c35285ef01d62b3c005869d08e204d4119822d01a21d5c4378c00801b003423880010042002400286610e720284215803a801b0004010800d11be268c03c88b8801b000401080910e7235fa000c0010a66)))) (q (q (ReplayFast.packedGroup 6 0xca42c2846f00ee00146f4886f195e3654229402180161764340868309820af402d8298800f0b74003401f97ee24a4009813f0052015a006c0c3018a022a002c47300ca21bc6ad4001800a000400e84ab006e00c40288009004a020c125808116c2200420e841b0d8201ec6b18a4b0342068c0cd819502361c94370808d1b8d0006026800500f6038c01b803100a200040258039003e00cc010880713e6003433940218072038c03e8a3e803f14345348809100e203c58189f30d820d04017809b02060b342f3802b1bad0006026800500f600dc000801f100e008200fc03113e602440248087003e013a010c005009a000421a80e3006e00c40088087003e0094013401f8316007c2dc8026803f17b429386030b5e340407a401197de0144126809112a20b145a187390e9e0fac64e806b012e0632000c00500f6038c01b8031006600441438021004a013c000801f129e096c2de899316a21fec3fa819b1606275466d81e517a5008603d803700a200844048807101e1cbc39d89f30d8234746048bf701961b9c03e8023181a01b2010c021004f1ed4030402181c601442e285c3004212ec260805b018e129c54c87fb10020a6458186c1057a336c05980a88043170c2e285b917de072c3438681004e008408185d900ae00bc0218801080a1b0404e402f9a3a30245fb8068802300dc04380110bb6014a014cbef005e1a0434184cb00510046286803700a2021c126809105521ecc40381c119b60b6407d807102061b9438f8011007619cc03f825b0ff61fd40fe87770e860dec09989ae80770aa412685c500762fdc25987f51a7a292c3a181330555004601b808705520144008803b0ce601fc12d87fb0172068c3d480a48077171410140118552093425980bb1a7900160028011001200ec4714011800a3a3c493800782ee37fa002c0050012017a002c007000a23941598dff0276234a002c0070c9a1f9451489f30e2600f4475809117ee011454c810111f6129c255805b000a031c057806309320042031c7e5012223ec15981ed053e0af40c3403d8c9a1f8c4ea87eb12f61f944f98a290a1a00f45f78151016901162e184b1166500f62e28673040e14e201dc64d0fca27cc0584007800e005c32687e513e6253c004803a805b1fec400872f0d820b2c0ae4007800e0134371800d8b7200ec29385ed0b6216bc0cc857f1a02364407a400791c6231c32687e312ae27543f289f3145223ac411800d0896323c5348da10d06283c5f284bb0bb200b45998673146e129c16e80c70186001c1dc806901320e9c02282150079001e28583cd1802001a016c5d912ae27542a885b9007616ec2e1852700ae1f2c2f5821517e22e7c01680c500c5003647188eb0aa20032022c64d0fca27cc6478c0910462ccc259805700d21f8c4ea8bef0f7e28a44738af3015a02840e782cd0089003632687e313aa2fbc3f686c30fca27cc25584c100ea279c32a8dff044e00341778a2c80b7030c600805a816b14340e081f08167038c028807d03dd02c601d894e815b132c2f08b88807b00f4031c063018e02d4008406780d2030403381030e0e09d40d781a68153132c26680a881570e9c53440a980e2008439480a8813f027c41140a985ee2cfc17a400d801a17aa046c17f03d5016e02d80b50701022e0028c9b018d01d62608b8880db025c05e4067858e0782031c0af0191016e061805b15ae02c202dc0ab0a5a16ba029c091197d010e5fb84b3038900b62d787b10152018a014c2db01a90096027806d0066145403380e3003a00a401280310b7200b401c84150efe1e045828052805b019c0718025005216e4018802d011611cc321898700b603940c9402d803a12ac01a804300b6007401a83e7010e190c4c3818f030212ac03a802d05d200da03ac5fd0bf61a3c07b801080db019c0718025024e00c2033c025006200a42dc867d009e328c0308033000201f44bf4053803600fa021c0f100e601b403b8a89016e039c01b807b1a7900a60128031009e16e4056803500ce038c03080cf016600a4039806d00ee039c5444029859609740c080510b7e17041a682b7011a015c02986e500ea1df4404880d0de21b0c05f8043005102ce0128031015a00d4033804f0b7219bc0598ca3006502ce071818100fa35e2033c025049600dc05680b30062019c0958b66816702b401a80b30071033e1258036816703f400e40ad849629e401b40a18d06178c04ccbef141e040a03acbef039e1a0a01ec0b3015a0042012c5330049008e5c68036804305fc0bd8172802f005c2fa803d0fca27cc00488e7003a00840a98022807b00dc327846700ea026401e88dc802f002401b801700bf007401d80a0802f005c02f40938a2a17744e4405f806e236c00e84ab16e1005e472800911ce00dc411801d050e033c2dc85bf0b8212ac04986530fca1f8c3f689f312ae1b0c33a82b700de047403486f9002e18cc0ca8189036a09d416482ef020612fc28140178f0606ec24e825700be005a067c037003a02862558b32812700dc04c84670125008e01b882311be0e9c20a87e5035216fc05040178c66008a003c007002d033624284b8800b128c00240c989360012063c49f000902c60588004818b12dc00240c38246001205ac129000902ce26e8004815f0eac00240ad89b20012055c3ad0009) (ReplayFast.packedGroup 4 0x261c0f9400f812a1f9a002c329000900360e38078801719e43fa87430ffa1f0c0438051006614541528089011e107420d81d102ca076414884890b39001e00780e3001612ac01b80510002001c2a88533005a2a62005c00f01c600dc00080070aee147c005808719120032007c011000e00040e3800f11d62424009c4ab08ce1f9a008c001000e15dc28f8c89001e0b4c006c00d1339003e000800719120044042864f0fc628544ea809f0156010400740118002054c003400d8aee147c006854a800f001c028803701c600cc0f48060801702441628807147e0042003c001000e24b442388eb11b20acc3268dff0fca1fac3f184b3096227cc515897b0f0e253c2dc8013122a002c4988b8100de006c484833901261f5406a81ad099207746ec400b929e16e4423804d0a661634290800b00aa2a242ec81bd14ba2422009c7e513e6253c3f189570fd625ec515892d11b20acc6ff84a7108e14cc0af89090496016400c8141032e01540498066800f00040038013010a193c3f189d5003e0b2c40b401f809a0082009c0070002193402687e313aa008401187e313aa1f944f98a1514d2009c04f800f0026007c47240138fca27cc09f87e313aa1fac4bd85150bb6227c2ab844b1cca2fdc00982230321003e00788e6804f02542338df68047)) (q (ReplayFast.packedGroup 3 0x1ec0288bd71ac612ac0c087ff100202dc05d8a4b069a1b0c360807705f22abc01f807304360054281840902c1002e003864300120014027807b004a005c125801d0002358c25580b708e604c4217832b019a01740a18011001500160038017000a021400c801c800b0004003800f0009004e003800f8a3e2d9a002c007002e00740028085003100160028007002e00740008047001e01cc00c400f8b0a11bc03b832902be05241c68411019900160788007002e002400e8001000a003c00d80131205006e32687e513e628ac5eb82c104961e5c08e849d0dca26bc5ec400f8956003a002c5850009006625587e68023) (q (ReplayFast.packedGroup 1 0x2e00080130013001403d8007001200940278017049600740198515001600e420a875b0fea19ca005c00700120014012801704960074000800b006a) (ReplayFast.packedGroup 0 0x18007002e00740008005001217d432080a3065e002c01c800d014d)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h48 h52 h56 h58 h59 h61 h62 h64 h82 h84 h89 h91 h94 h96 h105 h106 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u6 Z1069 6),(R u71 Z2004 71),Z2844⟩,⟨⟨(R u71 Z312 71),Z3979,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2269,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z574,Z4106,Z574,Z574⟩,(R u1 Z1655 1),(R (R u48 Z2456 48) u64 64),Z3488⟩,⟨(R u48 (R u32 Z758 32) 48),Z1842,Z2681,Z3699⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3906 u84 84),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1126 7),(R u106 Z2154 106),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z377 1),Z4003,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1482 32),(R Z2326 u125 125),(R Z3261 u125 125)⟩,⟨⟨Z613,Z4147,Z613,Z613⟩,(R u106 Z1721 106),(R u121 Z2519 121),Z3545⟩,⟨Z860,Z1883,Z2732,Z3762⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,(R u32 Z1168 32),(R Z2193 u59 59),(R u121 Z3036 121)⟩,⟨⟨(R Z447 u42 42),Z4027,(R Z447 u42 42),(R Z447 u42 42)⟩,(R u32 Z1536 32),(R u48 Z2385 48),Z3339⟩,⟨(R u70 Z664 70),Z1774,Z2570,Z3579⟩,⟨(R (R Z949 u84 84) u91 91),(R u70 Z1935 70),(R u62 Z2762 62),Z3805⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3955,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1277,Z2231,Z3096⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,Z1576,Z2424,Z3412⟩,⟨(R u7 Z706 7),Z1803,Z2621,Z3641⟩,⟨Z1034,(R u7 Z1971 7),Z2820,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1076 6),(R u48 Z2022 48),Z2849⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3983,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1434,Z2294,Z3243⟩,⟨⟨Z578,Z4112,Z578,Z578⟩,(R u65 Z1673 65),(R (R u48 Z2461 48) u64 64),Z3498⟩,⟨(R u1 Z795 1),Z1849,(R u120 Z2690 120),Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3912,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z385 1),Z4009,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u62 Z1488 62),(R u48 Z2331 48),Z3317⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,(R u106 Z1733 106),(R u121 Z2528 121),Z3550⟩,⟨Z898,Z1890,Z2739,Z3778⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3938,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1210 u84 84) u96 96),Z2201,Z3052⟩,⟨⟨(R u106 Z457 106),(R Z4034 u84 84),(R u106 Z457 106),(R u106 Z457 106)⟩,(R u32 (R u27 Z1540 27) 32),(R u48 Z2389 48),Z3372⟩,⟨(R u70 Z677 70),Z1780,(R (R Z2589 u82 82) u122 122),Z3596⟩,⟨Z963,(R u70 Z1944 70),(R u120 Z2780 120),Z3817⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3961,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1295 u28 28) u58 58),(R u48 Z2241 48),(R Z3100 u122 122)⟩,⟨⟨Z513,Z4060,Z513,Z513⟩,(R Z1584 u96 96),(R Z2430 u112 112),Z3425⟩,⟨(R u71 Z721 71),Z1821,Z2630,Z3654⟩,⟨Z1041,(R u7 Z1977 7),(R Z2828 u56 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),(R u120 Z2049 120),(R u120 Z2887 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3991,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1453 u61 61),(R Z2301 u61 61),Z3247⟩,⟨⟨Z596,Z4127,Z596,Z596⟩,(R u65 Z1685 65),(R u57 Z2496 57),Z3510⟩,⟨(R u65 Z834 65),Z1857,Z2706,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3920,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z399 65),(R Z4015 u84 84),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1493 32),(R u62 (R u48 Z2343 48) 62),Z3321⟩,⟨⟨(R u6 Z635 6),Z4161,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1748,Z2537,Z3568⟩,⟨Z905,(R Z1901 u69 69),(R Z2748 u125 125),Z3784⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3943,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1226 57),(R Z2218 u105 105),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨Z468,(R Z4041 u84 84),Z468,Z468⟩,(R u27 Z1545 27),Z2395,Z3378⟩,⟨(R u7 Z691 7),Z1794,Z2594,Z3616⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1950 70),Z2786,Z3825⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3967,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u106 Z2252 106),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z527,Z4081,Z527,Z527⟩,(R u32 Z1595 32),(R u48 Z2436 48),Z3434⟩,⟨(R u71 Z729 71),(R Z1825 u52 52),Z2644,Z3661⟩,⟨(R Z1051 u69 69),(R u71 Z1991 71),(R u120 Z2835 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1116 7),(R u57 Z2080 57),(R u120 Z2899 120)⟩,⟨⟨Z368,Z3997,Z368,Z368⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2317,Z3257⟩,⟨⟨Z607,Z4134,Z607,Z607⟩,Z1699,(R u57 Z2503 57),Z3517⟩,⟨Z849,(R Z1874 u5 5),(R Z2722 u61 61),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3926,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),Z2185,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z424,Z4022,Z424,Z424⟩,(R u62 Z1499 62),(R (R Z2379 u112 112) u126 126),Z3331⟩,⟨(R u6 Z650 6),Z1754,(R (R Z2563 u52 52) u58 58),Z3574⟩,⟨Z921,(R u6 Z1920 6),Z2753,Z3791⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3947,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1234 57),Z2223,Z3086⟩,⟨⟨Z481,(R Z4047 u84 84),Z481,Z481⟩,Z1550,Z2419,Z3385⟩,⟨(R u7 Z700 7),Z1798,(R (R Z2616 u52 52) u59 59),Z3621⟩,⟨Z1022,(R u7 Z1962 7),Z2806,Z3837⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3973,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2259,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R Z551 u28 28),Z4087,(R Z551 u28 28),(R Z551 u28 28)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 Z2442 48),Z3441⟩,⟨(R u48 Z746 48),Z1836,Z2675,Z3689⟩,⟨(R Z1056 u69 69),(R u71 Z1999 71),(R u120 Z2839 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u6 Z1071 6),Z2005,Z2845⟩,⟨⟨(R u71 Z313 71),Z3980,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R Z2274 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z575,Z4107,Z575,Z575⟩,(R u1 Z1656 1),(R (R u48 Z2458 48) u64 64),Z3489⟩,⟨(R (R Z789 u96 96) u112 112),Z1846,(R u120 Z2684 120),Z3701⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3907,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),(R u106 Z2156 106),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z379 1),Z4004,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u62 (R u32 Z1485 32) 62),(R (R Z2327 u105 105) u125 125),(R Z3263 u125 125)⟩,⟨⟨Z616,Z4148,Z616,Z616⟩,(R u106 Z1724 106),(R u121 Z2522 121),Z3546⟩,⟨Z863,Z1884,Z2733,Z3763⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,(R u32 Z1174 32),(R Z2194 u59 59),(R u121 Z3037 121)⟩,⟨⟨(R u106 Z451 106),Z4029,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 Z1537 32),(R u48 Z2386 48),Z3341⟩,⟨(R u70 Z668 70),Z1775,Z2573,Z3589⟩,⟨Z952,(R u70 Z1938 70),(R u62 Z2770 62),Z3806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3956,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1291 u28 28) u58 58),Z2232,Z3097⟩,⟨⟨Z501,Z4056,Z501,Z501⟩,(R (R Z1581 u91 91) u96 96),Z2425,Z3413⟩,⟨(R u71 Z714 71),Z1806,Z2623,Z3651⟩,⟨Z1035,(R u7 Z1973 7),Z2821,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1077 6),(R Z2034 u56 56),Z2850⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3984,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1450 u61 61),(R Z2297 u61 61),Z3244⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,(R u65 Z1676 65),Z2488,Z3501⟩,⟨(R u1 Z798 1),Z1850,(R Z2697 u84 84),Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3915,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),(R u106 (R Z2165 u105 105) 106),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z386 1),Z4010,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u62 Z1490 62),(R u62 (R u48 Z2332 48) 62),Z3318⟩,⟨⟨Z625,Z4155,Z625,Z625⟩,(R u106 Z1736 106),(R u121 Z2529 121),Z3563⟩,⟨(R u27 Z900 27),Z1892,Z2742,Z3780⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3940,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 (R u27 Z1220 27) 57),Z2202,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u106 Z460 106),(R Z4036 u84 84),(R u106 Z460 106),(R u106 Z460 106)⟩,(R u32 (R u27 Z1541 27) 32),(R u48 Z2390 48),Z3373⟩,⟨(R Z682 u94 94),Z1784,(R (R Z2591 u82 82) u122 122),Z3613⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1946 70),(R u120 Z2782 120),Z3818⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3962,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R u48 Z2242 48),(R Z3101 u122 122)⟩,⟨⟨(R Z521 u91 91),Z4062,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1585 u91 91) u96 96),(R Z2431 u112 112),Z3427⟩,⟨(R u71 Z723 71),(R Z1822 u52 52),Z2641,Z3656⟩,⟨Z1043,(R u7 Z1978 7),(R Z2829 u56 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1105 u82 82) u94 94),(R Z2059 u112 112),(R u120 Z2890 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3992,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1454 u61 61),Z2304,Z3254⟩,⟨⟨Z599,Z4129,Z599,Z599⟩,(R Z1687 u105 105),(R u57 Z2497 57),Z3512⟩,⟨(R u65 Z837 65),Z1860,Z2707,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3921,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),(R (R u106 Z2169 106) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z405 65),Z4016,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u62 (R u32 Z1494 32) 62),(R u62 (R u48 Z2345 48) 62),Z3323⟩,⟨⟨(R u6 Z638 6),Z4166,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1749,Z2541,Z3569⟩,⟨(R u27 Z907 27),Z1905,(R Z2750 u125 125),Z3786⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3944,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2219 u105 105),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨Z474,(R Z4042 u84 84),Z474,Z474⟩,(R u27 Z1546 27),Z2398,Z3380⟩,⟨(R u7 Z694 7),Z1795,Z2607,Z3617⟩,⟨Z1004,(R u70 Z1951 70),(R u120 Z2791 120),Z3830⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3968,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u27 Z1336 27),(R u106 Z2253 106),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2437 48),Z3436⟩,⟨(R u71 Z730 71),Z1828,Z2645,Z3668⟩,⟨(R Z1053 u69 69),(R u71 Z1993 71),(R u120 Z2836 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3903,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1118 7),(R u57 Z2081 57),(R u120 Z2900 120)⟩,⟨⟨(R u1 Z370 1),Z3998,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1478 u94 94) u125 125),(R (R Z2323 u105 105) u125 125),(R Z3258 u125 125)⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,Z1705,(R u57 Z2505 57),Z3519⟩,⟨Z854,(R Z1876 u5 5),(R Z2724 u61 61),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),Z2188,(R u121 Z3026 121)⟩,⟨⟨Z433,Z4023,Z433,Z433⟩,(R u62 Z1500 62),Z2382,Z3333⟩,⟨(R u6 Z651 6),Z1760,(R (R Z2565 u52 52) u58 58),Z3575⟩,⟨Z937,(R u6 Z1921 6),(R u62 Z2758 62),Z3792⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3948,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1235 57),(R u48 Z2228 48),Z3087⟩,⟨⟨(R u27 Z484 27),Z4049,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1552 27),Z2420,Z3388⟩,⟨(R u7 Z701 7),Z1799,(R (R Z2618 u52 52) u59 59),Z3629⟩,⟨(R Z1025 u5 5),(R u7 Z1965 7),Z2817,Z3839⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3974,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u106 Z2263 106),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R Z552 u28 28),Z4089,(R Z552 u28 28),(R Z552 u28 28)⟩,(R u1 Z1644 1),(R u48 Z2444 48),Z3443⟩,⟨(R u48 (R u32 Z749 32) 48),Z1837,Z2676,Z3690⟩,⟨Z1057,(R u71 Z2000 71),(R u120 Z2840 120),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z2011,Z2846⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3981 u84 84),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2276,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z576,Z4108,Z576,Z576⟩,Z1661,(R (R u48 Z2459 48) u64 64),Z3491⟩,⟨(R (R Z790 u96 96) u112 112),Z1847,(R u120 Z2685 120),Z3706⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3908,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),(R u106 Z2158 106),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z382 1),Z4005,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1486,(R (R Z2328 u105 105) u125 125),(R u120 Z3295 120)⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,(R u106 Z1727 106),(R u121 Z2523 121),Z3547⟩,⟨Z866,Z1886,Z2736,Z3775⟩⟩,⟨⟨⟨Z162,Z3934,Z162,Z162⟩,(R Z1186 u56 56),(R Z2195 u59 59),(R u121 Z3039 121)⟩,⟨⟨Z453,Z4031,Z453,Z453⟩,(R u32 Z1538 32),(R u48 Z2387 48),Z3352⟩,⟨(R u70 Z670 70),Z1777,Z2579,Z3591⟩,⟨Z954,(R u70 Z1940 70),(R u62 Z2771 62),Z3811⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3959,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1292 u28 28) u58 58),Z2233,Z3098⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,(R (R Z1582 u91 91) u96 96),Z2427,Z3415⟩,⟨(R u71 Z717 71),Z1814,Z2624,Z3652⟩,⟨Z1037,(R u7 Z1974 7),Z2823,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1086 70),(R u120 Z2040 120),Z2858⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3987,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1451 u61 61),(R Z2299 u61 61),Z3245⟩,⟨⟨Z580,Z4125,Z580,Z580⟩,(R u65 Z1679 65),(R u57 Z2490 57),Z3508⟩,⟨(R u1 Z806 1),Z1851,Z2700,Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3916,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1144 71),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u120 Z2911 120)⟩,⟨⟨Z391,Z4013,Z391,Z391⟩,(R u62 Z1491 62),(R u62 Z2337 62),Z3319⟩,⟨⟨(R Z627 u69 69),Z4157,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1742,(R u121 Z2531 121),Z3564⟩,⟨Z902,Z1895,Z2745,Z3782⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3941,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1223 57),Z2203,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u106 Z463 106),(R Z4038 u84 84),(R u106 Z463 106),(R u106 Z463 106)⟩,(R u32 Z1543 32),(R u48 Z2392 48),Z3375⟩,⟨Z686,Z1786,(R (R Z2592 u82 82) u122 122),Z3614⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1947 70),(R u120 Z2783 120),Z3823⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3965,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2243,(R Z3102 u122 122)⟩,⟨⟨(R Z525 u91 91),Z4078,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1586 u91 91),(R Z2432 u112 112),Z3432⟩,⟨(R u71 Z726 71),(R Z1823 u52 52),Z2642,Z3658⟩,⟨Z1045,Z1979,(R u120 Z2833 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1110,(R u57 Z2076 57),(R u120 Z2892 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3995,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1468,Z2306,Z3255⟩,⟨⟨(R Z601 u5 5),Z4131,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1693,(R u57 Z2499 57),Z3514⟩,⟨(R (R Z840 u82 82) u89 89),Z1866,Z2713,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3922,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4018,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u62 (R u32 Z1496 32) 62),(R u106 Z2360 106),Z3327⟩,⟨(R u6 Z647 6),Z1751,Z2560,Z3570⟩,⟨(R u27 Z913 27),(R u6 Z1912 6),(R Z2751 u125 125),Z3787⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3945 u84 84),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2220 u105 105),Z3083⟩,⟨⟨(R u27 Z477 27),(R Z4043 u84 84),(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1547 27),Z2399,Z3382⟩,⟨(R u7 Z695 7),Z1796,Z2613,Z3619⟩,⟨Z1013,Z1952,(R u120 Z2792 120),Z3833⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3969,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2257,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2439 48),Z3437⟩,⟨(R u71 Z732 71),Z1830,Z2646,Z3670⟩,⟨(R Z1054 u69 69),(R u71 Z1994 71),(R u120 Z2837 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1120 7),(R u57 Z2083 57),(R u120 Z2902 120)⟩,⟨⟨(R u1 Z373 1),Z4001,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R Z2324 u105 105),(R Z3259 u125 125)⟩,⟨⟨Z610,Z4137,Z610,Z610⟩,(R Z1715 u42 42),(R u57 Z2506 57),Z3522⟩,⟨Z856,Z1880,(R Z2725 u61 61),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1158,(R Z2191 u59 59),(R u121 Z3027 121)⟩,⟨⟨(R Z443 u42 42),Z4025,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1534,(R u48 Z2383 48),Z3335⟩,⟨(R u6 Z653 6),Z1763,(R (R Z2567 u52 52) u58 58),Z3577⟩,⟨(R (R Z945 u84 84) u91 91),(R u6 Z1923 6),Z2760,Z3801⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3951,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,(R u48 Z2229 48),Z3088⟩,⟨⟨(R u27 Z490 27),Z4051,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1553 27),Z2421,Z3390⟩,⟨(R u7 Z703 7),Z1800,(R (R Z2619 u52 52) u59 59),Z3632⟩,⟨(R Z1027 u5 5),(R u7 Z1967 7),Z2818,Z3840⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3977,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u27 Z1348 27) u59 59),(R u106 Z2264 106),Z3211⟩,⟨⟨(R Z553 u28 28),Z4103,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u1 Z1647 1),(R u48 Z2448 48),Z3445⟩,⟨(R u32 Z751 32),Z1839,(R u120 Z2678 120),Z3696⟩,⟨(R u6 Z1063 6),(R u71 Z2002 71),(R u120 Z2841 120),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),(R u48 Z2016 48),Z2847⟩,⟨⟨Z315,(R Z3982 u84 84),Z315,Z315⟩,Z1428,Z2289,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z577,Z4110,Z577,Z577⟩,(R u65 Z1670 65),(R (R u48 Z2460 48) u64 64),Z3495⟩,⟨Z792,Z1848,Z2687,Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),(R u106 Z2161 106),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z383 1),Z4006,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1487,Z2329,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,(R u106 Z1730 106),(R u121 Z2525 121),Z3548⟩,⟨Z868,Z1889,Z2738,Z3776⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3937,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u120 Z1193 120),(R Z2196 u59 59),(R Z3050 u91 91)⟩,⟨⟨(R u106 Z454 106),(R Z4032 u84 84),(R u106 Z454 106),(R u106 Z454 106)⟩,(R u32 (R u27 Z1539 27) 32),(R u48 Z2388 48),Z3355⟩,⟨(R u70 Z674 70),Z1778,(R Z2588 u122 122),Z3593⟩,⟨Z957,(R u70 Z1941 70),(R Z2776 u56 56),Z3816⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3960,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1293 u28 28) u58 58),(R u48 Z2240 48),(R Z3099 u122 122)⟩,⟨⟨Z507,Z4058,Z507,Z507⟩,(R (R Z1583 u91 91) u96 96),(R Z2429 u112 112),Z3417⟩,⟨(R u71 Z720 71),(R Z1820 u52 52),Z2625,Z3653⟩,⟨Z1039,(R u7 Z1976 7),Z2824,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1093 70),(R u120 Z2043 120),(R u120 Z2886 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3988,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1452 u61 61),(R Z2300 u61 61),Z3246⟩,⟨⟨Z590,Z4126,Z590,Z590⟩,(R u65 Z1682 65),(R u57 Z2493 57),Z3509⟩,⟨(R u65 Z830 65),Z1852,Z2704,Z3722⟩⟩,⟨⟨⟨Z88,Z3919,Z88,Z88⟩,(R u71 Z1146 71),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z396 65),Z4014,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1492 32),(R u62 Z2339 62),Z3320⟩,⟨⟨Z633,Z4159,Z633,Z633⟩,Z1746,(R u121 Z2532 121),Z3566⟩,⟨(R u27 Z903 27),(R Z1900 u69 69),(R Z2747 u125 125),Z3783⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3942,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1225 57),(R Z2217 u105 105),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u106 Z466 106),(R Z4039 u84 84),(R u106 Z466 106),(R u106 Z466 106)⟩,(R u32 Z1544 32),Z2394,Z3376⟩,⟨(R u7 Z688 7),Z1789,(R (R Z2593 u82 82) u122 122),Z3615⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1949 70),Z2785,Z3824⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3966,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R u106 Z2251 106),(R u62 Z3178 62)⟩,⟨⟨(R Z526 u91 91),Z4080,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1590 32),(R Z2433 u112 112),Z3433⟩,⟨(R u71 Z727 71),(R Z1824 u52 52),Z2643,Z3660⟩,⟨Z1048,(R u71 Z1988 71),(R u120 Z2834 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1113 7),(R u57 Z2078 57),(R u120 Z2896 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3996,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2311,Z3256⟩,⟨⟨(R Z602 u5 5),Z4133,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1696,(R u57 Z2502 57),Z3515⟩,⟨Z847,Z1869,(R Z2721 u61 61),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3925,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),Z2183,(R u121 Z2936 121)⟩,⟨⟨Z421,Z4020,Z421,Z421⟩,(R u62 (R u32 Z1497 32) 62),(R u106 Z2362 106),Z3328⟩,⟨(R u6 Z648 6),Z1752,(R (R Z2562 u52 52) u58 58),Z3572⟩,⟨(R u27 Z916 27),(R u6 Z1918 6),(R Z2752 u125 125),Z3789⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3946 u84 84),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2222 u105 105),Z3085⟩,⟨⟨(R u27 Z480 27),(R Z4045 u84 84),(R u27 Z480 27),(R u27 Z480 27)⟩,Z1549,Z2401,Z3384⟩,⟨(R u7 Z697 7),Z1797,(R (R Z2615 u52 52) u59 59),Z3620⟩,⟨Z1019,Z1958,(R Z2804 u126 126),Z3835⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3970,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2258,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R Z550 u28 28),Z4085,(R Z550 u28 28),(R Z550 u28 28)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u48 Z2440 48),Z3439⟩,⟨Z739,Z1833,(R u120 Z2674 120),Z3683⟩,⟨(R Z1055 u69 69),(R u71 Z1997 71),(R u120 Z2838 120),Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3905 u84 84),Z35,Z35⟩,(R u7 Z1124 7),(R Z2086 u42 42),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z376 1),Z4002,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R Z3260 u125 125)⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,(R Z1718 u42 42),(R u121 Z2516 121),Z3524⟩,⟨Z858,Z1881,Z2729,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1163,Z2192,(R u121 Z3028 121)⟩,⟨⟨(R Z446 u42 42),Z4026,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u32 (R u27 Z1535 27) 32),(R u48 Z2384 48),Z3337⟩,⟨(R u70 Z661 70),Z1772,Z2568,Z3578⟩,⟨(R (R Z948 u84 84) u91 91),(R u6 Z1925 6),(R u62 Z2761 62),Z3803⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3952,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1274,(R u48 Z2230 48),Z3095⟩,⟨⟨(R u27 Z493 27),Z4053,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1575,Z2422,Z3405⟩,⟨(R u7 Z704 7),Z1801,(R Z2620 u59 59),Z3635⟩,⟨Z1032,(R u7 Z1968 7),Z2819,Z3841⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3978,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1417,(R u106 Z2265 106),Z3231⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,(R u1 Z1649 1),(R u48 Z2450 48),Z3446⟩,⟨(R u48 (R u32 Z755 32) 48),Z1841,(R u120 Z2679 120),Z3697⟩,⟨(R u6 Z1067 6),(R u71 Z2003 71),Z2843,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
