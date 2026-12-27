import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2471313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419363537) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 119311307448473)) (node (node (lf 1302673) (lf 17114718431) (lf 1302673) (lf 1302673)) (node (lf 101716705222823) (lf 125356405981236) (lf 101716705222823) (lf 101716705222823)) (lf 6644392003) (lf 6376087631)) (node (node (lf 3691192343) (lf 3227943) (lf 3691192343) (lf 3691192343)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 16040911015)) (node (node (lf 4093878299) (lf 1187973) (lf 4093878299) (lf 4093878299)) (lf 279253966913945638) (lf 16040730831) (lf 68727060930637))) (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 14228267092) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 122610379350171)) (node (node (lf 1319057) (lf 1157564758855909568) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 139650191573046) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926090784102505085681668) (lf 6241787937)) (node (node (lf 18143619768329) (lf 3211583) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783081) (lf 1486237360290627659) (lf 62129454227529)) (node (node (lf 2214846491) (lf 14228168788) (lf 2214846491) (lf 2214846491)) (lf 31339772813353) (lf 7583965257) (lf 139104396091621))) (node (node (node (lf 1122439) (lf 16712016057) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 98966247473176) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866551) (lf 68725718605901)) (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 16107700336) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 59930162520133)) (node (node (lf 119309428007061) (lf 3244363) (lf 119309428007061) (lf 119309428007061)) (lf 3691405347) (lf 7315497035) (lf 136904835915977)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 679955) (lf 13503521126143398363182))) (node (node (node (lf 9887797121271134814212) (lf 17181941980) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 12886278184) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197695649) (lf 139103053717661)) (node (node (lf 117108257235091) (lf 3277079) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 136353669906516) (lf 15906218149) (lf 15906218149)) (lf 1035937878814244998) (lf 127558718357668)) (node (node (lf 87421711769747) (lf 3162479) (lf 87421711769747) (lf 87421711769747)) (lf 270245118056103956) (lf 15906611405) (lf 9150634525732254580904)) (node (node (lf 864779649745617040) (lf 13422878792) (lf 864779649745617040) (lf 864779649745617040)) (lf 9150449853405433495704) (lf 121510330671253) (lf 17114718383)))) (node (node (node (node (lf 286739) (lf 141303419347153) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 11275477032) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810909) (lf 119311240331416)) (node (node (lf 1433735) (lf 1153061708313116862) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 138550545711156) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 84022336846697872777953286) (lf 3244331) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 1908841)) (node (node (lf 6241394717) (lf 11275378728) (lf 6241394717) (lf 6241394717)) (lf 279253416822489110) (lf 14966972615) (lf 13429734148748914294828))) (node (node (node (lf 172037) (lf 2089209) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 15302008932) (lf 125906229469349) (lf 125906229469349)) (lf 11732696719070564040734) (lf 122060556427418)) (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 6308888608)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (lf 132503030833321) (lf 120410282221763) (lf 57731139051561)) (node (node (lf 2080595991) (lf 15301910628) (lf 2080595991) (lf 2080595991)) (lf 66524279136297) (lf 132505178595529) (lf 139104396091565))) (node (node (node (lf 1122313) (lf 141303956054201) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833759) (lf 6241820701)) (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234859) (lf 116561655005256) (lf 7315234859) (lf 7315234859)) (lf 5302198343) (lf 59930162274341)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 6241755205) (lf 132506789388489)) (node (node (lf 8191210140627843104918) (lf 10201653272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288703129) (lf 51132995625029) (lf 17114734831))) (node (node (node (lf 1286277) (lf 69826438225983) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 125355600674856) (lf 26940786663433) (lf 26940786663433)) (lf 1153027620231119008) (lf 1135028616763637916)) (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 126458467762266) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 61029808365639)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 12349513892) (lf 5436465223) (lf 16040960171)) (node (node (lf 2885984291) (lf 14630838362) (lf 2885984291) (lf 2885984291)) (lf 279256166205636650) (lf 118761551593620) (lf 62129856946257)))) (node (node (node (node (lf 1204357) (lf 141303419314353) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 12215001142) (lf 55528894308389) (lf 55528894308389)) (lf 11658900734477227884572) (lf 51133398278171)) (node (node (lf 1695919) (lf 141304358969537) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 109963377180726) (lf 128104984289445) (lf 128104984289445)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 100615985488019) (lf 3309873) (lf 100615985488019) (lf 100615985488019)) (lf 62125695688745) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 10805813403) (lf 12214902838) (lf 10805813403) (lf 10805813403)) (lf 12416639143) (lf 1712209) (lf 16980517101))) (node (node (node (lf 1220741) (lf 2089143) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 16107315312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117051) (lf 1810525)) (node (node (lf 1812127763) (lf 3293443) (lf 1812127763) (lf 1812127763)) (node (lf 11745468587) (lf 136351925076026) (lf 11745468587) (lf 11745468587)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 119307280507029) (lf 3293509) (lf 119307280507029) (lf 119307280507029)) (lf 8855234388183685070992) (lf 13893198019) (lf 66527500509225)) (node (node (lf 6375596055) (lf 16107217008) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 1080978823360086160) (lf 1957999))) (node (node (node (lf 79791760605864921497911300) (lf 8389492828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751483038) (lf 68725718556701)) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 131954818023496) (lf 4094009381) (lf 4094009381)) (lf 6912794691) (lf 486444291670442020)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 13758980293) (lf 128108474212521)) (node (node (lf 2214830105) (lf 12080701492) (lf 2214830105) (lf 2214830105)) (lf 136901614280857) (lf 50583239802948) (lf 132507192058063))) (node (node (node (lf 1679533) (lf 69826371108926) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325284) (lf 138549740404776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1597507) (lf 6376087631)) (node (node (lf 6641530511650192507012) (lf 3277089) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 468418346611163144) (lf 495453140528414758)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 101167217803412) (lf 6375989323) (lf 15973843114)) (node (node (lf 3422871587) (lf 15436144742) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 6376022039) (lf 508967238281003088)))) (node (node (node (node (lf 1335431) (lf 8892402629997261095088) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 1573009) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 423388948615217178)) (node (node (lf 270353) (lf 141304224686273) (lf 270353) (lf 270353)) (node (lf 128104984289417) (lf 126456051843126) (lf 128104984289417) (lf 128104984289417)) (lf 46734412161093) (lf 139652943691934)) (node (node (lf 819742003734659206) (lf 3178813) (lf 819742003734659206) (lf 819742003734659206)) (lf 11216124826914660876304) (lf 8560262142083443769480) (lf 66527500755017)) (node (node (lf 14832378013) (lf 1572997) (lf 14832378013) (lf 14832378013)) (lf 12819292311) (lf 7583965263) (lf 15906676941))) (node (node (node (lf 73735) (lf 17249018089) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 16912621692) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117039) (lf 6241869853)) (node (node (lf 5570256915) (lf 3211529) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 14228652116) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 1876069)) (node (node (lf 101715631349909) (lf 3227975) (lf 101715631349909) (lf 101715631349909)) (lf 3959857203) (lf 1679437) (lf 128108608659625)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 5704933443) (lf 69826572574799))) (node (node (node (lf 7379454313395251101828) (lf 68726725247036) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298467) (lf 139648178307096) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744825) (lf 121510733455517)) (node (node (lf 83417800140907063963435012) (lf 3227925) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 119860995244116) (lf 11611234469) (lf 11611234469)) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 3195245) (lf 50031738707987) (lf 50031738707987)) (lf 33538661720085) (lf 14832771277) (lf 136904835670185)) (node (node (lf 106113677910169) (lf 12483354682) (lf 106113677910169) (lf 106113677910169)) (lf 136901614182553) (lf 50583239688212) (lf 17114718439))) (node (node (node (lf 385055) (lf 17249067231) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 12886376500) (lf 97318121824421) (lf 97318121824421)) (lf 6644342851) (lf 1040479)) (node (node (lf 30238247673875) (lf 3195173) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 128106595147973) (lf 15638257863)) (node (node (lf 981886983818403986) (lf 1106053) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307680295) (lf 7449862223) (lf 1941613)) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (lf 12550750362) (lf 6308904982) (lf 141303419363565))))) (node (node (node (node (node (lf 286725) (lf 141303419347177) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 10200743953) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 136903762026649)) (node (node (lf 1433745) (lf 17114718399) (lf 1433745) (lf 1433745)) (node (lf 97318121824393) (lf 126455917625396) (lf 97318121824393) (lf 97318121824393)) (lf 3615931174303144902723) (lf 8523604059)) (node (node (lf 2080563219) (lf 3309863) (lf 2080563219) (lf 2080563219)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (lf 119311039013061) (lf 131407143297191)) (node (node (lf 6241361947) (lf 10200743941) (lf 6241361947) (lf 6241361947)) (lf 279253966913945622) (lf 13893198023) (lf 68727060930605))) (node (node (node (lf 873787397950718084) (lf 811059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 14630469649) (lf 125906229436579) (lf 125906229436579)) (lf 11732412989545260630046) (lf 121510733373595)) (node (node (lf 1450129) (lf 1157563659344281792) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 12886425658) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681079912863791333380) (lf 6308986960)) (node (node (lf 18143619751945) (lf 3244351) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849705) (lf 113813212455107) (lf 62129454227497)) (node (node (lf 2214846487) (lf 14630469637) (lf 2214846487) (lf 2214846487)) (lf 31339772813337) (lf 101553901283135817486237712) (lf 132507057823949))) (node (node (node (lf 1237127) (lf 16711884985) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 100065759117336) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866543) (lf 68725718605853)) (node (node (lf 84672462880915) (lf 3260685) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 16644571256) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 59930162520101)) (node (node (lf 119309428007049) (lf 3342667) (lf 119309428007049) (lf 119309428007049)) (lf 3691405331) (lf 5436448837) (lf 136904835915945)) (node (node (lf 12819095703) (lf 1105937) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 6107586627) (lf 13503584177088541343790))) (node (node (node (lf 1286289) (lf 16980476124) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 109962437656616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197630113) (lf 1135028616763703500)) (node (node (lf 99516339626131) (lf 3162395) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062946280693907620) (lf 138552693194836) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1035941177416278150) (lf 129757741613220)) (node (node (lf 102815008792731) (lf 3211631) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524872212) (lf 8707854109071898132676) (lf 9150666052579047833768)) (node (node (lf 864779649611399312) (lf 14227767303) (lf 864779649611399312) (lf 864779649611399312)) (lf 1531963) (lf 120960776315076) (lf 9372026984762097385646)))) (node (node (node (node (lf 548883) (lf 141303419347121) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 12080021521) (lf 55528894275619) (lf 55528894275619)) (lf 11658617006051033448476) (lf 136354006204568)) (node (node (lf 1695879) (lf 141304359002361) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 139650057355316) (lf 128104447402121) (lf 128104447402121)) (lf 111063963566275) (lf 8523604047)) (node (node (lf 87421443301523) (lf 3309867) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 62129454243941)) (node (node (lf 4093878293) (lf 12080021509) (lf 4093878293) (lf 4093878293)) (lf 105015777091735) (lf 16040714439) (lf 13429788193594314162220))) (node (node (node (lf 303109) (lf 2040039) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 15435874321) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405495) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 1342097980676988962) (lf 125356808634426) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907571876035) (lf 6174670880)) (node (node (lf 252219172996677640) (lf 3178821) (lf 252219172996677640) (lf 252219172996677640)) (lf 132504104607917) (lf 13758980291) (lf 66528037642313)) (node (node (lf 4228112411) (lf 15435874309) (lf 4228112411) (lf 4228112411)) (lf 66524279136281) (lf 132505178579145) (lf 139104127590605))) (node (node (node (lf 40134926082057) (lf 1153058409375531192) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7084410014100092207262) (lf 8389369933)) (node (node (lf 29139004465171) (lf 3211535) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703013) (lf 119860189937736) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 486445941139456068)) (node (node (lf 7969822186296669536392) (lf 3178845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638579237) (lf 7315497029) (lf 132506789388457)) (node (node (lf 1318945) (lf 11274616839) (lf 1318945) (lf 1318945)) (lf 136902151184565) (lf 51132995624981) (lf 16175194319))) (node (node (node (lf 1679493) (lf 8523726942) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 126455112319016) (lf 26940786647049) (lf 26940786647049)) (lf 1153027620231053472) (lf 1135028616360984732)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 131956025983066) (lf 7449485359) (lf 7449485359)) (lf 44535120437257) (lf 56631493189671)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 12349513876) (lf 6376005711) (lf 15906463915)) (node (node (lf 3422855203) (lf 15301640199) (lf 3422855203) (lf 3422855203)) (lf 279256166205636634) (lf 120960574849172) (lf 62129856946225)))) (node (node (node (node (lf 1335429) (lf 132506789224625) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 12482723857) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 423388948615282762)) (node (node (lf 927837191354318982) (lf 141304358904001) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 139652943790286)) (node (node (lf 711652314142883974) (lf 3178809) (lf 711652314142883974) (lf 711652314142883974)) (lf 62125695672361) (lf 7969930299079227113608) (lf 66528037642343)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 12416639127) (lf 5436465229) (lf 16175177933))) (node (node (node (lf 1351813) (lf 1892535) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 16643981329) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372719) (lf 6241869909)) (node (node (lf 3422740499) (lf 3326211) (lf 3422740499) (lf 3422740499)) (node (lf 102815948431523) (lf 138550948364346) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 6913024067)) (node (node (lf 119307280507017) (lf 3342661) (lf 119307280507017) (lf 119307280507017)) (lf 8855301943827497320592) (lf 14698537163) (lf 132506789404901)) (node (node (lf 6375858207) (lf 16643981317) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 1080978823225868432) (lf 69826572574823))) (node (node (node (lf 110512261243017) (lf 8389492796) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 131951596797976) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588483047582) (lf 105181121517887267174711324)) (node (node (lf 46731190542357) (lf 3326223) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 136352864600136) (lf 7315234853) (lf 7315234853)) (lf 6912860231) (lf 486445941139210276)) (node (node (lf 32437539397651) (lf 3228003) (lf 32437539397651) (lf 32437539397651)) (lf 29140480991253) (lf 14832738507) (lf 136905372803273)) (node (node (lf 10625473221738958618640) (lf 12214255623) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115288604825) (lf 50583239802900) (lf 132507192058031))) (node (node (node (lf 918828892453732484) (lf 69826371108926) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174991453258285064) (lf 139649252048936) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4765294659) (lf 8523604059)) (node (node (lf 7822122132367603810436) (lf 3293473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (lf 468418346611146760) (lf 468430992672604198)) (node (node (lf 120409073868947) (lf 57349) (lf 120409073868947) (lf 120409073868947)) (lf 1499191) (lf 7449731147) (lf 130857723052202)) (node (node (lf 6644097059) (lf 16107044871) (lf 6644097059) (lf 6644097059)) (lf 12752216234) (lf 5570617367) (lf 508967238281003056)))) (node (node (node (node (lf 1597575) (lf 9445818464107209818288) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 13422362641) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 414381199000682522)) (node (node (lf 401425) (lf 141303956250817) (lf 401425) (lf 401425)) (node (lf 128105521160329) (lf 131953610063926) (lf 128105521160329) (lf 128105521160329)) (lf 55530505183301) (lf 6376104017)) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 8560262142083443753096) (lf 66527500754985)) (node (node (lf 14832345237) (lf 13422362629) (lf 14832345237) (lf 14832345237)) (lf 12282290327) (lf 5436448841) (lf 15906676909))) (node (node (node (lf 188423) (lf 17249018073) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 17046683665) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117023) (lf 51133398294605)) (node (node (lf 3025491222364862709779) (lf 3227913) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11745452195) (lf 14631305306) (lf 11745452195) (lf 11745452195)) (lf 7822338331541218279556) (lf 59930430972003)) (node (node (lf 119307817394325) (lf 3342663) (lf 119307817394325) (lf 119307817394325)) (lf 3557187619) (lf 5436448843) (lf 136905372803303)) (node (node (lf 14966595743) (lf 17046683653) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 5704933395) (lf 69826572574767))) (node (node (node (lf 368669) (lf 141304224653533) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 98967321215016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691323553) (lf 139103053766861)) (node (node (lf 83418980732527781374738436) (lf 3277077) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 125358553464916) (lf 15906218155) (lf 15906218155)) (lf 127007486189767) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 3244397) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524986916) (lf 15906513101) (lf 9150666052579048063176)) (node (node (lf 106113677893785) (lf 1572871) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433594024) (lf 121510599237829) (lf 16040911055))) (node (node (node (lf 647199) (lf 17249067199) (lf 647199) (lf 647199)) (node (lf 101716168335525) (lf 109963242962996) (lf 101716168335525) (lf 101716168335525)) (lf 5033746499) (lf 778271)) (node (node (lf 1677910035) (lf 3227941) (lf 1677910035) (lf 1677910035)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 119311039013063) (lf 15638257831)) (node (node (lf 1286173) (lf 139269) (lf 1286173) (lf 1286173)) (lf 34638307680279) (lf 14027448523) (lf 68727060930661)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 104466155389082) (lf 5503500310) (lf 132507192107185))))) (node (node (node (node (node (lf 155655) (lf 132507057856721) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 10201735192) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 136903761928345)) (node (node (lf 1695889) (lf 17114587327) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 131953475846196) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 6376087583)) (node (node (lf 3691175955) (lf 3162411) (lf 3691175955) (lf 3691175955)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 15503777959)) (node (node (lf 2214830101) (lf 10201636888) (lf 2214830101) (lf 2214830101)) (lf 252231819058266134) (lf 14966972619) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 679987) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 14630920282) (lf 99517413531813) (lf 99517413531813)) (lf 11732696719070832541726) (lf 122610245001371)) (node (node (lf 1712273) (lf 3162371) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 109963645616186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681115943859833552900) (lf 6308986912)) (node (node (lf 252219172996694036) (lf 3277119) (lf 252219172996694036) (lf 252219172996694036)) (lf 132504104607919) (lf 120410416455883) (lf 66527500738633)) (node (node (lf 4228128799) (lf 14630821978) (lf 4228128799) (lf 4228128799)) (lf 66524279136309) (lf 114912858317001) (lf 132507057823917))) (node (node (node (lf 1368199) (lf 141303956185305) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 102264782405656) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866527) (lf 6241820749)) (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 16913006716) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 55531981545509)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 6241787981) (lf 128108608430249)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 6107586579) (lf 13503584176538181550126))) (node (node (node (lf 1417361) (lf 140754468831452) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (lf 869299194036617376) (lf 995415378645057692)) (node (node (lf 117108525670547) (lf 3195163) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 1035941177349128326) (lf 1062977070777794724)) (node (node (lf 120407194837147) (lf 3244399) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 1695823) (lf 9150666052578913616040)) (node (node (lf 1335331) (lf 14228185172) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 990910679573102740) (lf 1974385)))) (node (node (node (node (lf 548899) (lf 132507057660081) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 12080783412) (lf 29140078370853) (lf 29140078370853)) (lf 11658900734477227950124) (lf 136354006106264)) (node (node (lf 1433759) (lf 141304359002353) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 102266795671606) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 8523603999)) (node (node (lf 100615582834835) (lf 3178801) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668971721) (lf 66527500755045)) (node (node (lf 6241361941) (lf 12080685108) (lf 6241361941) (lf 6241361941)) (lf 12819308727) (lf 16040845519) (lf 13429788191944442740780))) (node (node (node (lf 565253) (lf 2039991) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 15436226662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 120960977551514)) (node (node (lf 3422724115) (lf 3227907) (lf 3422724115) (lf 3422724115)) (node (lf 1342104577880981547) (lf 126456320278586) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 117111747289283) (lf 6913040483)) (node (node (lf 88520954929301) (lf 3195205) (lf 88520954929301) (lf 88520954929301)) (lf 132504104607913) (lf 14698520779) (lf 66528037642281)) (node (node (lf 6375596059) (lf 15436128358) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 941365585509941392) (lf 139104127590573))) (node (node (node (lf 79790579942186610048679940) (lf 2072701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 119856968712216) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751548590) (lf 8389369885)) (node (node (lf 46731190509587) (lf 3244303) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 125357748158536) (lf 4094042157) (lf 4094042157)) (lf 6912811079) (lf 486445941139456036)) (node (node (lf 7969822190145161576584) (lf 3277149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638579221) (lf 7315628109) (lf 136904835899593)) (node (node (lf 2214846493) (lf 11275395112) (lf 2214846493) (lf 2214846493)) (lf 101716973658265) (lf 46734814781461) (lf 16175194287))) (node (node (node (lf 1417373) (lf 8523726910) (lf 1417373) (lf 1417373)) (node (lf 31338833158153) (lf 131952670539816) (lf 31338833158153) (lf 31338833158153)) (lf 9445602264933327044768) (lf 1826911)) (node (node (lf 117110136316053) (lf 3211553) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (lf 468418346611163204) (lf 61029808136231)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 101167217803412) (lf 7449747535) (lf 16040681643)) (node (node (lf 6644080675) (lf 15301927012) (lf 6644080675) (lf 6644080675)) (lf 270248416591036442) (lf 990910679573102740) (lf 62129856716849)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014928) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 12483436602) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148527) (lf 3468402267056396386330)) (node (node (lf 1187857) (lf 141304224751857) (lf 1187857) (lf 1187857)) (node (lf 128104447385737) (lf 119858981978166) (lf 128104447385737) (lf 128104447385737)) (lf 55530505150531) (lf 122610177917086)) (node (node (lf 819738705199775878) (lf 3211577) (lf 819738705199775878) (lf 819738705199775878)) (lf 11215841098488869093392) (lf 8560226109437932765320) (lf 62129454243913)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 5436465225) (lf 16175177901))) (node (node (node (lf 1613957) (lf 139654621610166) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 6241869901)) (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (node (lf 11611234467) (lf 139650460008506) (lf 11611234467) (lf 11611234467)) (lf 125907840344261) (lf 6913024035)) (node (node (lf 119309428007063) (lf 3162439) (lf 119309428007063) (lf 119309428007063)) (lf 8855301943827497287824) (lf 14698504387) (lf 136904835916005)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 11511025036863824265240) (lf 696403) (lf 62129856897103))) (node (node (node (lf 6198790635083801870468) (lf 8389361724) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 121510733455565)) (node (node (lf 46732801155093) (lf 3178773) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 138551887888456) (lf 7315365933) (lf 7315365933)) (lf 98531217785703672605851654) (lf 130307766132933)) (node (node (lf 50031738724379) (lf 3309923) (lf 50031738724379) (lf 50031738724379)) (lf 33538930286629) (lf 15906480331) (lf 136905372803241)) (node (node (lf 88521357631641) (lf 12214919222) (lf 88521357631641) (lf 88521357631641)) (lf 136902151184553) (lf 46734747664404) (lf 140203907735759))) (node (node (node (lf 253959) (lf 69826371108926) (lf 253959) (lf 253959)) (node (lf 3837174995301750325256) (lf 100067638165556) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5033730115) (lf 6376087583)) (node (node (lf 7822230220957683957892) (lf 3326241) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 114912455614661) (lf 495453140528185382)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638441930791) (lf 6375989319) (lf 15839346858)) (node (node (lf 6644129827) (lf 16107233392) (lf 6644129827) (lf 6644129827)) (lf 12752216218) (lf 6375923735) (lf 508967238012370992)))) (node (node (node (node (lf 1335443) (lf 9445818464106941382832) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 13422960712) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 423388398255423514)) (node (node (lf 663569) (lf 1157564759124410608) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 136351656640566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 6376103969)) (node (node (lf 18143619768341) (lf 3309885) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 1663051) (lf 57731273269289)) (node (node (lf 990879889489084564) (lf 13422862408) (lf 990879889489084564) (lf 990879889489084564)) (lf 855785096552431766) (lf 62127843418185) (lf 16980484301))) (node (node (node (lf 319495) (lf 17249018041) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309487) (lf 68725718605909)) (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 12550791339) (lf 15302393956) (lf 12550791339) (lf 12550791339)) (lf 8412634141899923931268) (lf 57731139264581)) (node (node (lf 101715094446217) (lf 3162443) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 5167996997) (lf 132506789404873)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 745555) (lf 69826438291535))) (node (node (node (lf 630813) (lf 140754468831452) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744817) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 3162391) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 126458065109076) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 129757943210180)) (node (node (lf 10404368998033204142098) (lf 3309933) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986900) (lf 14832738501) (lf 9150666052579048063144)) (node (node (lf 725166411895472272) (lf 1572999) (lf 725166411895472272) (lf 725166411895472272)) (lf 9150449853405433594008) (lf 121510599237781) (lf 16040911023))) (node (node (node (lf 647215) (lf 141304358887647) (lf 647215) (lf 647215)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (lf 5570617411) (lf 8523604047)) (node (node (lf 30238650343447) (lf 3309861) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 128107132035271) (lf 128108608413863)) (node (node (lf 2214830107) (lf 1187845) (lf 2214830107) (lf 2214830107)) (lf 30239992635415) (lf 14027448519) (lf 62129722662989)) (node (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 6308806678) (lf 141303419363561))))) (node (node (node (node (node (lf 286727) (lf 132507057856689) (lf 286727) (lf 286727)) (node (lf 29140078338083) (lf 11274616849) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810925) (lf 136354006204616)) (node (node (lf 1302663) (lf 140203773386943) (lf 1302663) (lf 1302663)) (node (lf 101716168335497) (lf 136351522422836) (lf 101716168335497) (lf 101716168335497)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 3691241495) (lf 3195179) (lf 3691241495) (lf 3691241495)) (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 279253966913847318) (lf 16040714443) (lf 68726792429613))) (node (node (node (lf 73733) (lf 6577340466) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 15301640209) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719070832476190) (lf 122060556427466)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 116560715481146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 51683221176352)) (node (node (lf 252215324504653832) (lf 3309887) (lf 252215324504653832) (lf 252215324504653832)) (lf 106114751766697) (lf 13893214411) (lf 66527500738601)) (node (node (lf 6375612447) (lf 15301640197) (lf 6375612447) (lf 6375612447)) (lf 31339772715033) (lf 132505178595533) (lf 139104396091597))) (node (node (node (lf 1630343) (lf 141303956185273) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 12886147096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833775) (lf 8389369941)) (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009387) (lf 17047224446) (lf 4094009387) (lf 4094009387)) (lf 4899528771) (lf 59930430971973)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 7315529805) (lf 136905372803301)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 106115288703145) (lf 1744981) (lf 16175194343))) (node (node (node (lf 1679505) (lf 2089087) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 1153027620231119024) (lf 1135028616763703452)) (node (node (lf 117110136283283) (lf 3244315) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 1892455)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 101167217803412) (lf 5436465227) (lf 16040960203)) (node (node (lf 2617548835) (lf 14630469639) (lf 2617548835) (lf 2617548835)) (lf 33539064487963) (lf 120960776315028) (lf 62129856946281)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419314385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 12214255633) (lf 55528357437477) (lf 55528357437477)) (lf 11658900734477227950108) (lf 1794139)) (node (node (lf 1695903) (lf 141304359002305) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 12886392886) (lf 97318121808009) (lf 97318121808009)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 100615985504407) (lf 3211569) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 128107668906121) (lf 57731273498697)) (node (node (lf 6241624093) (lf 12214255621) (lf 6241624093) (lf 6241624093)) (lf 101717107859607) (lf 8781650092566125297862) (lf 16175177957))) (node (node (node (lf 1122437) (lf 2089191) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 16107044881) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 122060489179290)) (node (node (lf 5570207763) (lf 3260675) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 131953878499386) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 84122774184073) (lf 3227973) (lf 84122774184073) (lf 84122774184073)) (lf 7084346957107568115856) (lf 120410416439491) (lf 62129453998121)) (node (node (lf 4228112407) (lf 16107044869) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 1080978823360118928) (lf 9298240007367613317292))) (node (node (node (lf 79791760533807327459983364) (lf 68726792364093) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 125354526933016) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548574) (lf 68725718556749)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 126457259802696) (lf 7315267629) (lf 7315267629)) (lf 5302181955) (lf 468429893160960036)) (node (node (lf 7969822190145161560200) (lf 3342685) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 14027432139) (lf 136904835899561)) (node (node (lf 2214846489) (lf 12080021511) (lf 2214846489) (lf 2214846489)) (lf 136901614280873) (lf 51132995510293) (lf 140203907735783))) (node (node (node (lf 1679517) (lf 8523595838) (lf 1679517) (lf 1679517)) (node (lf 2066251531580122365960) (lf 136350717116456) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1153027619828400288) (lf 778331)) (node (node (lf 117110136348821) (lf 3244321) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 138553095848026) (lf 7449468971) (lf 7449468971)) (lf 468414498119122952) (lf 495453140528414790)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 12148048020) (lf 5302214727) (lf 15973843146)) (node (node (lf 2886000675) (lf 15435874311) (lf 2886000675) (lf 2886000675)) (lf 279255615845777434) (lf 6376022087) (lf 62129722695761)))) (node (node (node (node (lf 1204359) (lf 9445818464107210014896) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1572881) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 423388948615282714)) (node (node (lf 139273) (lf 141304224751809) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 125356540198966) (lf 128105521225897) (lf 128105521225897)) (lf 55531042021443) (lf 139652943790238)) (node (node (lf 819742003801809030) (lf 3309881) (lf 819742003801809030) (lf 819742003801809030)) (lf 11216124826914795126800) (lf 8560262138234951729288) (lf 62129454243881)) (node (node (lf 10805813397) (lf 1572869) (lf 10805813397) (lf 10805813397)) (lf 12819292327) (lf 62127843434569) (lf 16980484325))) (node (node (node (lf 1105927) (lf 2039929) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 16912449553) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117047) (lf 8389369947)) (node (node (lf 3422773267) (lf 3178761) (lf 3422773267) (lf 3422773267)) (node (lf 12550774955) (lf 13423345736) (lf 12550774955) (lf 12550774955)) (lf 125908377215173) (lf 13060754226330580041762)) (node (node (lf 88520954912905) (lf 3211591) (lf 88520954912905) (lf 88520954912905)) (lf 3691421747) (lf 981897982156300482) (lf 128108608659657)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 11511308765289750265880) (lf 6107603027) (lf 62129856897071))) (node (node (node (lf 7379382255801213173892) (lf 68726725247036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 138548666662936) (lf 127005875314855) (lf 127005875314855)) (lf 106115691389105) (lf 139103053766869)) (node (node (lf 46732801187861) (lf 3195157) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 139651399532616) (lf 11879686315) (lf 11879686315)) (lf 113812943986883) (lf 130307766132901)) (node (node (lf 50031738740763) (lf 3178861) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286613) (lf 14027432133) (lf 132506789159081)) (node (node (lf 106113677910173) (lf 12482723847) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184537) (lf 414377900465750036) (lf 140203907735727))) (node (node (node (lf 647175) (lf 17249067247) (lf 647175) (lf 647175)) (node (lf 3837174995301750308872) (lf 102266661453876) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5570601027) (lf 778319)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 4058562945784431853606) (lf 136354743648356) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 119310502125765) (lf 16040927463)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930775) (lf 7449731143) (lf 15973564586)) (node (node (lf 3615787041520735256611) (lf 16643981319) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 104466155389082) (lf 6308905030) (lf 508966138500743216)))) (node (node (node (node (lf 1597587) (lf 9445818463007429755056) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 14227767313) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 122610379350219)) (node (node (lf 1187977) (lf 1157564759124410560) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 138550679928886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 6376005665)) (node (node (lf 13745439023113) (lf 3162431) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849709) (lf 1486230763086635074) (lf 66528037642341)) (node (node (lf 1302559) (lf 14227767301) (lf 1302559) (lf 1302559)) (lf 1515577) (lf 7583965261) (lf 16980484269))) (node (node (node (lf 581639) (lf 16712016089) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309471) (lf 51133398294557)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 12550758563) (lf 15436611686) (lf 12550758563) (lf 12550758563)) (lf 8412670170696942895236) (lf 57731139264549)) (node (node (lf 119307280490633) (lf 3195211) (lf 119307280490633) (lf 119307280490633)) (lf 3959873587) (lf 6241755211) (lf 132506789404841)) (node (node (lf 12819095707) (lf 139271) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 680003) (lf 69826438291503))) (node (node (node (lf 630829) (lf 17181941996) (lf 630829) (lf 630829)) (node (lf 8486322021408760414342) (lf 102265856147496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744801) (lf 139103053717709)) (node (node (lf 99516071190675) (lf 3227927) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 131955623329876) (lf 15906250925) (lf 15906250925)) (lf 927851487757353094) (lf 129757943210148)) (node (node (lf 10404369013426501156891) (lf 3342701) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 252230719546621972) (lf 15906480325) (lf 8855486620552901755048)) (node (node (lf 864779649745649808) (lf 13422362631) (lf 864779649745649808) (lf 864779649745649808)) (lf 9150418326558640242840) (lf 119311307415701) (lf 17114718415))) (node (node (node (lf 9961593105864873607174) (lf 141304358756543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 119858847760436) (lf 128104447402149) (lf 128104447402149)) (lf 6644359235) (lf 8523603999)) (node (node (lf 2080579607) (lf 3211559) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 16040911047)) (node (node (lf 1946378261) (lf 1089553) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 14966989007) (lf 62129722662957)) (node (node (lf 93469629776035) (lf 17046683655) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504349) (lf 136903762026697) (lf 132507192074417))))))
set_option maxRecDepth 524288 in
private def p2471313 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d84664c8311421319e05180a1073e0eac6334cc78142027c0a380c5195d33164478a189987104c4374cc1905228d265fca210cda03dc65ec5b50bf132ee06280d506d6283265cc0a501461f2465bc791103532d63d88818996716d42e84cb18f621bba657c5b50ba532b60e786a898e3028c04f839f075631c2655c88d10bd32a6051809f0e121c9c1538a08994f20b45084ca58cf221aa651c1011409305e24e8c16994316843fb4c9f899a1bca64ec0a3013e095c14e4c9b882611aa64cc3b908dd325e3d886f0992b18c42f54c9389361b2a648c5bf168d323e24685ea991b1de44314c8b847e1bca5acc5b90b762d02454c971115122ae455849716b12d365a6807e991304042fd4c8782020e12642c5a10fe1320e19b83829903028c05083a518ce286263fc0d106b92f6e06a8bda98fb17741b74c7b938225f404a80f901fa2cb263cc3f3142931ae2628c6b0d9531de45e806098eb028c050839f074a11942158a1098e710c42354c71854a095c5084c6f8b6a3192636c72518bd2ca659488be98d7123428a4b47914e2d1a634c4cd0bed319e6318a1098cb03542e94c63886e11b2630c0d506b9317e24e86ca98bb01fc3e088d112a225a249ec96f1279316e24385510981316644c8c5790c2217c33087a698ab0efc12b82a498a7156c2ab86dc98a3157425d4c4f8aba1302624c85f0f5a3122626c6e11351312e42f87a918932d4c4304c47875a012c0954c45836e070c2354b538cba2d4a621c7d50b5220725f7c1990ac22fba620c32d08cd30fe3bc86dc987b12142f14c3b8e7e206261cc66f0d49309e20c8be4980b00b4013871917412f261808262963f30644c7473b8e121cec3a3897b984e26aa4b9cc05136604044c7897307660ec44c3898b10662c7c4d549739792262c08080ff131e20cc4d5883113762ebc4bd89730cf22f944358c0d0f7e302e03f8423180f233c4b38924979330140808997131e0ee441989ab106226ec4d980f70052009c5ee812b133e301c5db89a7187226bc5e4889918152f260e5899707722f94209839d046a2f2261cc0f70f662efc43584130bea0e7411a86f4981720c44dd89b3113a2f942098c0b185a261a61bc2290e961b7a61ac79110b930ce26686ee9863195c4314c2f805600a460c4c2d84521d2c615c78f0dbd2fc62b58bf0978b0f1c5e24c29805a009c3958c1697ab00b40148bd4984f2edc4d34c25878e234e1968464916b01fc45a88d2984710041f54c218b421aa260fc5bd0cde185a60ec1730c5d306e41285d498330cdc1af4c178b4213ca60ac5a10cda1aa2609c17307f530463d18072981f1e3c40c4c0d8f7a21aa5e3c67d10e52c7e1cf8b1f176e2f1a58fc71917ba266c58f899e981700ac01383b9073a20cc11a89ab0e3609ca604c4b70db91e9e3d38bee980f1c6458f899a980b0404416898e98071ecc600c6ad0ddd2ffe2668bfd8d5a1bca5fdcbdd133d2fe635687b30e161bc25fbc44107e92fd6183809297e719f43548bf18ada21aa5f7c7a900e52c7e384870d0e36269c58f898697db12cc2f148e392de238a5f5c1c708a52fa6437857910d923964b888e497cf1dec3858b9097cb19e44374be389622f46291848a97930ee4419883108da26ac4dd8bc90cf2261c435832d17a12f862fb857710d52f7e3dc886a97bb00b40148bdb8b6a17525ecc4ad0bc52f5e3d6807297ab191c2ec4bd38cda21aa5cdc02d00522e6a5e8c7b3135d2f3e336886e979b10c41fa4bcb8ce621ba5e4c71b0056009c1394bc7977a269a5e2c32d08dd2f0e29a862e97830f5419682a4977f1ecc4364bb78d5a2eda5dec22906d12eee3ab8751135e2ee63bd89a6976f00b401586ce976b18dc42a4bb392da24025d8c88f10b92ebe19c8bad805600a41af4bab896e146a5d4c79710bd2e9e26985f70af21bba5d2c8cd174725b449c4ba1899a13ba5cfc5bd0d02134c2fb4b9d8c62184a5cdc5b70ba92e66447885e972f0ce4200835a972b0cdc1d0835e972712743674b918d5a1b325c7c7810f0601825c6c5df06dd2e2e0f688c91196229c45588f71152085c357800e97131b8436f855f0f4a01ca5c3c6e10dbe157c25d4b818b162e025c2c2bf0eed2e0e3e3877697030c2c0494b7f82d605cc0b88b7f00460acc15c80730a4a024a5bfc16b02e214a42978073055e024a5bec5550c592dee2e884c5091a122a5bcc107020a2cb25bbc8a7020e2dd6464807e96e703142e94b7184021b8a5b7c0c506bd2db61fa81c70c512dae0b9862896d3125c3654b6782020e0a5b2c49d0ba12d8e11f838096c304042fc4b5f8ac21dba5aec87710bd2d6e348868f01252d66454800e96af033c2e94b558dc61b743a7822c967f003c1098b3e96a7196c0394b5188860fea5a7c16b16712d364658b4b80c22d2645588be968f22940074b458a6a1dd25a1c0d71683003c59fc061114a25bc45e4b3d8e3e1b3259dc8c912de251259cc79f0f3a01ca59bc533166b1a3c3134b33883221b2598c4d7165f14bc2454b2d84860914595c00f00fe22a44b888ca965322ac593c8cb00fd2c96243876e96470f140a64b2181da17a258fc4b7163b08a43704b1b95061c4c5424b1995ba1c4c56f4b17951e0e9453c4b1596262bdc57f870b16092c4e5898af30e262bd2589c70d0e3e2bf2588c031017e064c0ba808100e5) (ReplayFast.packedGroup 6 0x127424b85d3127219e465cc82f147924e608d89c1012a17dc2fc86a30d4a15a40d1818509aa24e44b688ef03a532de6318657144216d466c8a351452270404a897d0c621c343568db30c16046c65b85d1092e174c3778ba70de617ec2fb82f316f202a433d88e180fe0424467896711c132de2628a1918c6195c66c8631146a36cc303860b0dce28842da80a50142027c65c8a3d0cf217442fc848d01ee14542e980c5028a0f4c65b875c99731b9c05280a30142027c4478cb90ba2123428a875d07a611ba65cc88f197136d619c835a997f223c65f4db3945228846d98a3d0d5a1c342da89c1012a25f42e8848d092e34dc5d386f30bf62de46644db38b6a19e42e8848d1a6e17da66cc82919b136c63858daf893a13b266cc82b145a33646b9ca31147a34263d98ca499b3342444a8cb918c6342432b8a21112a20ac5168a3d19b219e43a98ccd143934266b98d09146136b605280a30f1e340c40f4dab8ea63512684c829143228f444d86791a1136a611a86f29b4f12343654d37814a027c26284cd1a6d366638586ca9ae718c44158a2d1472369c6d28d9910a21dec6b98a289b33366438488510ef628a43a6874f143a282426686f5047e329a6ccc8510ef21dec6cc4da780c6019c3354da58f6636426d1c78f103d303e05280a30f8e303a6bcc5ff1af1368633c8cde9b3f08445ca4d9d904a174a6cdc6ad0e2233c2697c4131a5d363e0c386a4996f22646c78a3d196e21b26ccc6dd1451365e114829c9b2b03542ec4d938f621dc26c3c3d308c933ce31183f499df104c4364ccb81820fd2631c06300ce19946798a25014a028404f863119de28c46c38a3d0b7a19bc66f8ccb143a28142fb85f9098a03dc6314d239a460d7a6c3c6731b0e33a45164d878dce16f43398cdf1382025443587bb0f721a9443781a500fe23344b689390bee184c23d84d49a8b029404f89c5010a146428d84a909c933be6a28cef1b0d35166c38a251a8a32e451e4d458ce635126c8c829147932de05280a3196d363e05180a1193536362de8d8b8d5a209a6c4c5370edd361e03180670cd136163188d0a9b07051c5024d81814a028c3bc8d7f8f8e20626bec04b04e535ee3d8886c9af31d345d5c0a5013e2eaa6bbc67319bd35d63d98d609ae7123425b8a1d1ae31c546b7c4cd0b4213b26b6c82b0fc535ae39b8c089ad316f43378c689acf19bc66f4d658e9230226b1c747103d3586339886a9abf08a46aec7390dc1356e05180a11ab30f2c2374d578e721b726aac37f0de9354e1c18b7907013546466807e9a9f1f244444d4d8202352e26685fa9a931ccc36e4d4181ee0512679ca2500c6019c33286691a82180450e85bd0cde33cc51e85f71a8f133469cc82f145933ce3378601143a18c469c866f19e5351605280a310d632de3d88cb69a83350451e8a05199716f43378cca9a8318c46a04d438e9628226a0ca0517ca19cc43582f50b7a270404a86a50d46073c5f8807f119625c449f86130bee14ec69fc47b0a3d34f62de85f89a7701fc467896711e2074a69cccdf146131c61d98c71141134c66988431143134de2898a1c9a630fd443b8d310c461dbc42d8a391a6b1de4699c63110a134c631880850102019c0318177003e14dc3b7877910b6214451c4d2f81ee0e0a696c2bf07f534ae3bd86ca9a4708445044d1d81ee17f2660c5bd16c12dee6888b7b1981344e3bc86de96f734446648d13147228645bd8a051a2219b431880a301422d841d58101104a16f44288383144a1de4209861f1a55343e6918a0896f734b450c8d1d14622dec33686310142027c07683c9029e18046874d2d943234443188d13147228346948a150862028c050808501021a5430f88510ef234ae235887d0edd318e63181469a53100442a4d27874a3322692c0f70bf1348e62a8a2c9a4322043b74d1d9a22347468fc893143134766888a19110a346e05180a108d5346611f83849a2f1de468ac7c91035344e5bd80850102195c34a4d11810a020434c4d0f99be2872686c8510f621de440d4d0b8ef62142645c6ad1915342605180a110de104c2358a189a0f0fd450a4d058ef22142681c89b1431318e2f0851296eb028c050888f18c5229e453824516e934061e98a1899ff054430b4cfd8ef2217a658c4c5196133de0628cf699f7039c1b74cf9911a32e21edc3db01da0f8267bc48d0bd133d61088b9099e71e4405280a319de33b440d4cf184221b3a677c899143133b63d8886a99d71de43654ba5974a01fa674c7b310d5339e06a835e99cb1c243a6875914522824671c6ad19c308fc3784cdf8b421a8a66ec3d51431336e661846a99b302940518791103d335e309886b0a3a33563d8876e99a31e4442f4cbf814602841cf846f14312dee04280810d3228842da866d0c62021404089c513021a5465f861f0c4220a4418860b19a22dec2fc8caf01ee031466a80c303ca008a66ac349023616d44e0897d0bf217dc2e88caf015211cc00788a5114e235406c8cd3830a1a92668c11b0b6a19b431889c513022dec2fc8caf01ee0314061802303ca33425bdc5b516f617da668ca11141a16d44e0897d012a17e42fb85d1195e02a4083847301ae003c45288a711d6074c3524ccf828204d40614ccd8b6a31a2663c14d140932fe5108cbf0b6a19b4318808501021a646638a051997)) (q (ReplayFast.packedGroup 6 0x16f42f78b2d15b206945bf86a50c62189a708c101066e17e433d8b2d18d7031c05d4bc98ee20adc40c82bd0b5616a4039809302c60fd25adc23516b62b9441a8b8b8e8a38ba5adca1f13c6219c449882f15be38b456e4b49862a01845a4890e925f214c42886cb0812101c32584771203018425088c111a725b449748cd85d20b9c1c0428385062f243a88e11064e28844d0846907ea064471042839c822f2456d839b15262e2c52581011c622b841d58467065a2b7c71f8321061e0f8c1328a1f13c61fcc3fb87b116b616442b68ae5106a234c3dd88cd0bfa31ac26282830e0d2336346886900fe0e1c1c188cd068225b4480824896b71ec4417888915ba19b45ad882516c139065e48adb07362a4c5c58a4b1c622b841d58467065a2b7c71f8321061e0f8c3a2829115ba20d41b48a7d066e3902722c971125938c65e4882b10522b745728467065a38c2721ce0908d12e2e56d8bc907362a4c2738265143e267c4f180531c220c3c196832115be38fc7218e45105e2b9433c87f30fee1ee43dd85910b3e31ac083810500fe232c4b8892d1bc6080415183690e0a29f428a8213091a2e2c3654c6b8bf217f44108c6a9c8b2b744f283f317220afc10082630545390e5e48e0d15b638441968adf1c7e0c841878ae107362a4c1f1874505222b7441a836914fa0cdc1d28e418fe62d6e43389e5143e278c51087b1111219b45ad8ad90b7a17e42fb81070dda38641c04e3f8ef21dec71ec85f15c538465e484669c1b1d64689c60510952f261cd8a9307c626847068e3515c22f2423183f51c221d445de8a7d066e0e947118e1d149604041c18385046a344c5728e3f106938be3d888691c79344e3a8832d15be0c3c50f89e310ce20bc3058add1c5e38b41478d130fe5388e05f819301e938465e4832d15be118c187839b152638d45708e0d07c62b6c708836b14fa0cdc1d28e1d149604041c18385046a388c57288350e8a38fe65286790f6238f62fe84c50e0d38e60fd82329c47287c4f18867111e20bc5718add0ef638b43f94e1d80a60512708cbc907ea0cb456f8327073638d44f28a21134202fc0c980f500e60da410d82011c22129c295848b09b22b7441a8b91111e38725e4c39b152638d45708e0d144226845e48adb0ea22ef453e8337074a38e45258101070a08d41528e231c77072c2324e398ea2014c1538201044e0d7c062814503b638825e4cbc91442384a5e4c39b1c6a28844d0805317922b9441a86790e8a0a9c15287011c722b7c23281cb03b61aa41f9859105b220643c980729c7328844d087e5113a11940e581db0d4a2ce471bc63110c52f261cd89e51126223c4178adf15c62b743bd8b9104020a741f982bf179138d64158829113638ce56e8ae51c63342456f4e2f9c5a1fd46f98591098a1462716ce190dda06cc2fe4e2b83fa0fca708ce11004538a602986050299389e31b88509c4b04045254e238092014c5258101075604a2710c073096a1e6436e4e1f85b20fca665c465036e332c08c4e0d873627946658e0d023138763bd8ae29c37090c35a86f09c331ed43db8c0780fe301c21348d38f66234c5718467061e33f43f94e178a5a189a59dc5a3167601fa70ac2bf07e5384e1fa8def08c9384605f83f49c1f08041ad4e0d837a0fd26f0c4ab0db9234e3bd87f3061e119a1cdca2113420efc419882d15ba2b841cd870916321c3438c88d315b62b246f08e0b944238261fa8def836a06440ee4de1865a014c0ed82a71822089c6f7439b877e0e6c1ce823510622b944198add1bc22b2426686f31042381e33c85f69bc3378456d83bf10622b944198add0ea232943d887b315be0cb433c878f103216442328e0583961aa26f0c3bf07360e7411a883315ba1ab46f08c9f159137864198add0d5a0efc1cd839d046a20c45728a21134237843788adf0f620cb43ab83f30cf20adc23281cb0d52164440c879307ea06440394e03899a37ca700cc4115bd37f66528ae487370e6c07b83bf10622b944198add144237f456f832d0cf237745648757054a119402981b703ba37fe0c883f49be737cc3774dfd90622b944198d0915b937ee24685910a2537e6298848a9bef1d4436e4df58b7a2b626f9c8210bf537c60b383f491a72b7458c871b11a629926f7c0731bdb12d436e4deb85a62d2a6f4c7790ee130463d28c109bcf0c546f2c07f1b66243249ac96f1269378e36686d30d5e12826f0c6ad0f661bc26efc33f08320faa227cb33151d1136227808d0899377626685fc917b230c4b388f1117a25bc464886f10d60bd4210807f17e615dc0e98ddb820217f26c7c64d1b1e21526ecc4211baf1a344374dd5887e2e026e9c6610cbe01ca6e8c6770d52373e2b485f69b9b1c343794b87970e372e01a86e09b93156c2d64c5f8d5a317a6e3c49d1595371610e86de97eb01145fa4dc386461f5c40e4dc1806200d42f44dbf954e2a945548dbd8b6e2d926ddc9dd012536e619c8337151936de4fc80929b6725bc4644d81806200d42f54961945a258465c4cb78e7a36024b0c6f9147228a404a897d0c6219e442a88510d461a946528be5030e0b543bd878517e20bd403087c1117a24e64b789608df328a465b8cd918c628b432b8a210b6a029404f86310ba224e4246849d0c16287428986f90a3524e65168c630cae28842da86310ba2) (ReplayFast.packedGroup 6 0x38445708b190e561c7c564828195b60fcc15f83270642232c1fa8b5b0e0e1e6414080731cb706442344e11905238445724e598f1e205a720c8bf1793119c1e98bc89c1708d47174bc99c1611aa45fc8bf15be226c570832d0f620a0c3848a211792139c3928adb0f1e1dbc40c857b0a9e16b25e4cac9117e2b7c44c8ae3065a1ec4141870913ca28844d08bc90ef22ca4428863715b22fbe0b583f4971f12ac2454b5b87e60afc465870704f21b7a465c4db09b23902464c7990ede154436e48bf8f6222fc57287b315ba22fc3f28283144226844158ae1113a1c7c56d879710c60fcc3b78553056e01cc0ca83f4917f1f9445ec28311222b844178b18873707041fa4283850632944654283917e2b7c19688bd144226841418ae308d6217c5f78860850722fc56f832d171e0f1c53e88cb117a2d6c570828315920e6c549846b03962322594c7930f2a01ca45fc28315922e3c1e983c714fa0e6c549839f117a099459488be9c7b2ce442f4ccb856e0fca594c8bd144226845948ae310be21841fa819516712ca64658b8f078e29f41cd8a93143e267c4f187b90f7638f46ec8b29199538060c68854971f22f45c78e009b6736cc03f4b8f85062b242d08b8e9c7b376472f8e5a971f22f44f28a211342119c234830f06420c9c3fa87f707ea1ec43bc81b50322024c0398b7f8a4e1dba465cae5117a0e6c54982831592232c1cf83d3078e292c53e833716fe04044178e0315b922fe19b8a4b143e267c2d087f10fea1de416788cd062a243c4b888bf1c7a39645c74e618aba1b8a465c8bd0506232c5644e3b8b221aa25a7c7c90f2623e6296876e9197119c234830f065a072c56f85a10fea1aa43d8866d111122f61cd8a9316b62b841418ac9143e267c4f18b4f15be0cb4449889915ca2b8c71d839f07a60f1c5258a7d1cbe232c66586791179232e72f83371bb2099450f899f13c6399c436886b083e19f403f88cb12e222fc47c8e611cca215420380610a8e152c35584f30242048c1c2835f03ce085a733c3371bb22b7c4648e670cfa15b42bb86a309e2213c091835c9ccf0cdc60387b10ef2397c56f8a1f133e278c03f88cb11a225c44a888bf12d239847328adb10aa1d2c203881900c216442a586a309da1f0443486ed070138ee1cd8a9316b62b845a78adf11322b8c1418ac911262b941968ca51cce29f471d88c89ccf2d3c56f889315ca0e6c549889915c60a0c5648be5083e287c4f186791b1e22f46528dd9133e30945de81cb15b62fcc3548e6100fe166c42988d100c22544168896917221f02732c64b109e0184496c2d306b5232672f8337074a301c3d88dd904ca287c4cf89e317e601fc46588c912e225bc45f892d116e332c3bc8e6115b61d2c40c85910d521aac434864b109e398c1c1835d023e0132731c4f109e611cc2524e618f0a1e1c0304e5f8c9a397620488549997214c4288409080e192c0304c0785ea0bcc1c04b4f87362a4c5ad82831592332c1e98a4b169e301a72dcb29171d2d3e43387e51442268444e867919be2d8431885bd15b2218c5a783f49cb30344204835c9caf0adc1714c0785062b2466583d314960e6c54983c714fa0cdc1cf83e3143e278c2d0810107060e141788e570cf619dc6034e578d5217f40e784c9180d395619b83a51ca7102472788549ca30c3c71d4e4f831a0d72726cb61104a0e12665cccb15ca2d6c1418ac90fca393c44e4e419c82024a665cccb07360a0c56489e5111e2b8c2d0882f15ba133427884ed009212341f982bd057e098c152830f19421de43bd86dd15b5332e6658ae51c9a2b8c1418ac91c9f168433c8cdf0d5218c40e58465061e32343fb4e419c820fd2726cccb16b61f94426889c918b01844a888c49c971a0c724c5bd0bed391e41086ca9c8305b40114ccb96b62b843f2839b15260a0c56489e514421684303882f15ba1d6c2668bbd09da13c453e848d00920fcc19b83a5057a0afc1318ccb061e0a446508e138ef21b8a665c29d04020d7c0628ccb0296384a71ac63715b12d6e1ea8e3516b63802716c7b119492d6e50f882915ca268451083d51c6a2d6c571882b15ba1ecc1cd8a931c5a0a0c56484cd10d61a2c4f1886d083e376403f88c912de24344658971117e1a0c56c866d04ca267c6018adb177a29f47208779171e1b7c0bd8409044e215403986311c2d39063f98853080e0c5271fc48d09d938c60dd846c9c5b0a0c564874f0e861d5456d8add15be13344148c0315c938463d9882b15b92e2e19b810107460e125adc85f10c2119c23482df0ac20664039492f81ee0e12141c28307a6292c1e38a7d07362a4c19b8b5b04ca139c1cf8e1115ca04041c18385046a19e4435892f17162b72710c6ad15b524be3d884e7143e267c3d98adf065a1d5c40b87790f1e1e4456d8ae30d5a24bc4134e11866e0f8c50f899f13c6219c5bf8101070a0e0c178882f15ba386c6f984d309a238440d28c069c2304a40928051018e22e4454c8a9001d3826704846a926325444984b7f8f622224417866d15ba04041c286ed0bf92d6e1cd8a9305060f1c53e833707aa0f4c525839f07c604041c2838316fe2b945ad8ca496ff0a0c1cf839b15260f541e38a7d066e0f4c525810107060e141f189e5143e267c4f18a2113422d6c417887907ea0fcc56e81511be613442698e110b82))) (q (q (ReplayFast.packedGroup 6 0x26cc4fb8a33160a295435286a303a2073c765c59f0b322d32764c5030a0e2062763c0ef06d53b167628a5d0766290a762c3ab075228fa761c3b3009609da760c63715e13afe57d872714e53af60dd81dc9d77304403984b90dc53ae6182830903fd3ade54e8ab11d3a2c3275ac2bf16521dc2759cb290edd3ac62f385eb09521832757c0910b0a1ddc4f682c09d5b16242c2848a9d5701ac03486691b013aa60e281169d4f16242724ea59d422a8a751c419151d3a8674e8a8e9d3f07040ba4dcb8066372a74ec41910dd322e57d8a731606322c5504e9b8b1a1f8c74cc08d0d311a5e019803106d91a4e34b808f0d253a5e04580870d313a563fe88030edd3a4e0e281189d231c8c3968af680b3027c02c4e8f936a28d40394b11896214d42f5876f13da18b43cc8b109d1b18dc5734e8b803a0c041608065002d3a2654b8a0114e93a1e526810115293a165bd86690bc52dee2f4819b0bc527f65bd865513f93a0e19882df1d030b5c3b84e7f8c6e254a73ec487095a38e273dcd2910a21dec5404e7980de05d273bc6ad047e39d641386f31cd717cc1c24e398ede27b43d74d898ee2300e37189e983f627a2500c211172d27f630f865913da01ca4fcc0e706d527d625889f18a6a122a4f6c76f05b61dda4f4c2d90459279659284b91b1127861078b9093bb1c2c60140239362008a4eac9a113a927464cc89d0939b26444e649c9937227224e2c9b51389270e4de89c292eb26744ba4971931a25c24b7c98512dd25b64d6896c92cf26a44b34959931225624aac99512a9254e4d28952930310ac1fa40939302024a4a8c98112a124fe4bf893e808300bc020403792ee00da494c025125127660198e3892f30be47354059805e016202ac02f00a9015e0178056809f025c027404d812e0132028c09700a1013e01c804e809b00e4026405180720142049c9790125006e00d8092803300640494017802e024a011c9f5004527564f2802293a3277401149cd93aa008a4e4c9fd004527164fc802293872804011497593c2008a4b8c9d1004525be4e4802292db27c4011496793da008a4acc9cd004525564ec802292a727a40114951938a008a49fc9c3004502260448022810f021c0114047808e008a022c045004501060208022806f00dc011492992ea008a045c08b0045010e021802280c324a4030400f9252003a47ac92911e901fe4a8807e9163254445848f392a223ca461c967118522ce4b388b2915f259c45746b792da1ada456c96d115923ee4b688fa91bf25b446f48d992da236245dc96d1175247e4b88958920f25c449f490592e2241a46bc97111ad23764b7891e91a325bc48248cf92de237235bc9530d6d231e4aa86b680ff234403f48c3919e01fa030c8c700c1230646080609167230c030400f9166003a458c8b1001d22be457800e915b22b40074e73896e1b8270cc7b31c31317e3878c5e96f300ec5bc4b2d807a2cb2625c8991895229601588a49b9b1ab46e64dab8bfe36aa706c3d91c1937560238dd49c530f647144cf58e2233d2640c39f190130be1d28c2e862f026c18b431981360c620e9c09903a5036e01480da862b026c18a42158056085210bc02b042d042601d8108849300f41244247807a091a125c03d0495135601f84d4894700b425144a1805a1282252c02d0949013e013804e809b009c02645a3813a168a028c02700a1036601480d89c730b6471c4e71912e217a737c3cb06d139ae0518e6a9cdb0f1c5de4d5b912e356a6e4c0a51b91303e3998c0e98a300d46284c4f806a313a2d8c0a50b61139602384e489bf011c26f44e1808e1382271c04709c512fe01a84be80b3010402c45b3814a16ca2d6c0a50b5916be05285ae81e300c407840f3806203ca07ac03101e90cc60518330865f028c197433581460cd20f0c0a103c10156020805483c702840f140578082015a0eec0a103b92e060238b808227010c08941178086045a08ac04302290986022826084b7011412d41198086046225dc03509750cce051833283bf02840ef425f808a097a131c04504c50976022825c898300d426044bd806a12f2261c035098508ce0198232845f00cc1174231806608c2116c033045937be0508dee9c4700c47114c5b806a316a452c6ad0d661ad40078217114a25bc47b4e6b85ae0cca734c0530299399e299862685030a042188dfd15c9399629987749c8714cc3b74e0983b611ba6fec41317c937c62c6857f10392f2640b8581103d232e29987db0edd22f6299858e85070e8c5b34281917a2b244658add05020a0c4158ae10e562f22465c2830e2a1c6456f8ae1065a0f5444d8466917b22f44654bc98f8e2b7a5adc41f10d922f645e87d9050122fe029814e917b22f41418a21117e2b8458c832d1c1122fe1ea8467065a390a45ec28316b62b8458c8add0e1a2b6c14087f90e12279451089a10dba1b7c6f884b5044e01ca140c8bf117a0a045648bc915ba20bc6fe4bc985061c5438c8adf15c20cb41ea8466850322f4141870913ca28844d08bc9065a2b7c721882b15c21c7c1404e438506288458c8ae107aa38347214bc9917a2f22704c46707a63822720c76b0c5937c636e86df095608746f88022917b22f44654e11844e1b7a45ec89311792d6e44888cb95ca329445fc2830e12279451089a10f6222fc720832d15be) (ReplayFast.packedGroup 6 0x106c20e886b104217dc2fc8ee3007e11fc37485771e12354410186b68a771a4c1f1853b144a3c8457c4f2986221fd2790c9a9145236fa512c69307c614ec2e38ed7144a2bbc54489b714e22c3c2de82111e41289678d8a251e4b3c944d24f27883a106c5a64f2586723c8e2de88269a3720cc5354a259dae3c1c68d89a5934a28946df4d1b9e2e20842e382111a36265c790c5f70bf23c244374f1f936a28d46df4d1b90de104c10888210b8e3c7c68d8dbe9e3f21bc01285f71e1217e278ec0db115e236a78dca0d131a36fa78cc15916813c5e4c48a091b7d3c5646c88c09e1306bc771803f083621ac2bb88c31b66236c4788f150c2e1a940aa8f089e2b0ce431c863518ee0ff41b08db501520eb406d4f138b4213c2784c3e503a60eb46da4f07937a28f46df4ee9807e106c4358577174a1352771c09d01321aa26dfc8610cc238f229dc53b082636fc7718aa71326275c5558a77155218cc2db866f0ba2127424b85d301ae033c30b8f130c253b8e7718ed91dd220a476d866f0b6a3c22774c66f15cd3b96512801b002e00644a94ee390523b8c56d89a713d62a0457383391e0d3b8e77285b51dc629fc2fb8ee90bf13b8e2da8ee31e13268c4f38a2314ce2bb410883af1de13b8e19c85b5104e18cc356882f0b6a2bfc7718a6a9df3128c007893289d311fc2b485d30ba2033c27485431e1136fe6df8ef89dd32e6c31985d30c261744054847b0a7a127401f8ee89dfb0ce44134ef99dae21bc55a4dbf9dae36fc4378ae49b7f3b5c6df886f15e136fe6df886f15f536fe77e886f151514ee29d88291dae3be4553899313ae2aac53b8aa90c6616dc6df85d1195e185c30984e7092e035c0678f129dcf3b9c0ad4f138bee17e477d81a9104e056c19d88ad11cd3c460d180b102fa056a77cced71df229f4540898b139e29fc31985b70ba2185c309849d093e125c0ac85f71dd315bc77d8827068a3ba277dc6ad0d623bea787ce9d1e1b20b453a4ef986723b5c77c8adb14ca2b8c1088ad90b7a278c4cf88270d5a1abc35888610c62185c3098159115a25042fb856f1df6147c394849b0a821b4a785c82d15253be619c8ed71df2269c4f58ae71e0f18cc2de88270ba232bc3098479019e14f42fb8f070ade3c26251892b126a2d1c35a84d49ddf106c7774f078bee13a43514f0591be3542781c82d152d3be677c8ed71df93c060e98eff916623c277ec6330b6e0ce44138b9b0ba232bc30986ad0d5e1ac424e80cf0bee3bee01f856f09aa003c49d4ef994ce3be41d08ef49df316d41088a2313ce268c7784ef5905a2a52778c339104e0d7c6da86af0d62035c06783fd168e31dc4e3c6450acf127c2e8453b8a76159c5708af715da2ac454385b7067220bc6c58afe8acf14ec44487b1138e159c52f8aab0e4e20c44178a8d19c62ab22b3c56715b63b9656c8a7d0b7a0ce441788270d5a2b722b3c56714b62a043938831105e3b7453a8a83067e39da2b3c3390ace16dc19c86331dca269c4f5882f15e6209c35a86b3195e17443098b9f0d46033c2a18ee98a3e22b44a04ee586723b8c4178d8b14d53b8e19c83af04222f742e8849f092e209c657835b0d6217dc35180d7019e0ff401f809d1681271e29d8ed9138e19bc55449c7938e3b6e3378a7e938f0ce44e34ed98cde2b624e3c66f0acf2b9c2da8827105e1ab4574453b9dae14ec5708a6f15ee2bb45438ab115860ce41088eb71de20e7c1e08ce714a914ee77a8ed70a762a9c4eb8a1314ee2aa431985b71ac232bc30b86130bf221bc35180d7019e159a29dcef51dae3b6476d853b073e0f04437886b083a106c7718339175e271c5348a65140e272c53385bd1dd1271e43589c715b6287c4f18ad9149608442de85f706be209c2bb80c70d5e3b924e3c9c701aa0d7c1088ae71def18cc65749c7938e280c7778a4c9deb3b5c5868afb137627fc51d8a73156a2b945788a8b042216f431983af06721744413849f092e174c1ad86170d6202ac0bf83fd168114ee29d8ae115da3bc45614ef391d6074a778c6331dd93bbe2db86330d461a945f888c311e2074c0be86169ddb1a940e584689dd7184c357851e8a7714ec55389d714262aa431985b71ac2174c30b86130bf221bc35186a5030a02ac2b3c1a902b6159c17a8ee791ca2c9a29dc53b1dce29a45328a5b14ce0ce42de89cb130e281c437841d08363ba631988270ba6185c30986af0d621a8c055856716553b9e1d78a7d14fe18cc2db8d610c2e21bc0ab841b1dc514ee76c886f10d6107420d8ee306722ebc29d8a6914ca281c4e58a670b7a17dc31986130bf2209c2bb85d10ba611d40548ee58d622caa771ca7d139e282c53f86330b6e17dc2e986a50c2e17e42bb81850156047459388d701b114ee437841b083a21ac19c8ee315b627ac5138ae70b7a17dc31988270c2615dc35184810a762c9c483851e9dc72ebc19c886f08361074393821106b60ffc1fe846908ce072c187827104ee08d401e8097073a03dc7708d3d15b13b863528bf30c8a2d3276cced91dbf29841d78a789db321bc55c8a6114f22af455d85b51db13b7676e83a9075e29d276eca5b074a297276dce9d10de2a4c52e8a75152e2a542da83af1db30ce4108863306b60f9430b4ed78cf219bc5784ed5867e0e02769c2b10ee53b4631b8aec9d9f15fc2c485189d9b)) (q (ReplayFast.packedGroup 6 0x364e200885307d221b43bc82a91b253f6e7cc815697c31a2c5f04fd98aee17da7e7c68b18193e9e3c3878516813e663238d289ddf19f47d341f39b663e64593415782ae07cc7774fcd9d961a8a7e2ca850f662a0a777ceef15113f066d98b271ef63f0477685d29f83034c0648f9998ee124c45448ab9eaa209c367834511553d5635886af11513bbe506898d1f11173633c8cbc85df1d2440b41f382ae3d542e68a71161e07cc1778a569ddb16e42dd88a885df03541d689b7146e27ec19c860f1f163cd41af82031f8a3f0420e8419083621a454f8fbf181a3e62137c1fd058107ce53881f3075e3bbc58541f38c1e29c40f98f2d161507ce56289b7146e3cd44fd811b1dda0bbc20d841d1f163b8433e8b271ef636cc63b88b71f7e106454f83c108260ce42da882708ce07cc187826f0ba212640274eed9e6a3e2c1018fc51f82107420d88691dc117367aa81570b9a3bb27c7c7970dbd3bb651e89bd1f1117367c785cd1dda0ebc51a89b51f113f2e45a8d511276237c08480cf09aa3ece24e85d48b9b3bb419c860f1f1e3f3c2e68bad1f163cd41af80d51fb23f2c7e682ef083a106c33c8ee19f66074c77042ef86720d7c06a80cf1e6a3e2c5d6886d10de19fc33e82ef1f7e36cc59388b711d6243463b88e51ef6074c0ae86ab07de166c2cf81ef009e0c5c13742ef85d60bbc179826f07de09c40ae873111ce22ec0274fd986722eb43938fd71de200e401e82729faf025c04d82768b9b3f3c2e64fd587d23f4e15487709f8f127439485d110422e4a2e6c3390b9a0d7a7bec2eb05e609c22e6cfc7146627dc4d985cd1ef93f461778b4c9f9f0ce4307802b0422080c1068f8b1f963f347e08fc510d2107420d8ee11f66074c06a8fbf17e2303435186451ede2314463c8270baa11e44634fcd92ee270462489ea9f8b21bc33e867f10da3e2c101802b06723f141068203042200ac19c86451ef63dbc4628b27104e1efc17788c708f20fa41ac85d49f9725fc04a8c49144d3f165ab8fc50b7217447e4c479104d3f1645788ad11d235440ae8fc49f8f26d451a8c4915ed173641085cd19fa1b427e2c2ef07dd3f0e6d98b2718ee3dec24f85d89f833e2c435886d0cfe19f420d8fbf9b6635445938c771ef6124c5ab88ac9de30ce410887271eee3bc25abc5bb16ad124e2dc84930ba13ece47588ed1b663dec7d3cbf10d453bb67d3867910c221bc2098e9d0c6216d46328fb31dd93ee60e586a49f4f3ee47d3885e9f7b05443144fbb893a1b4a7d3cfa710c13ee666c88609f6f1ecc55f4fb587c620b47524f63957a3d8c3a387b315813ece1eb83c314853ec6416844e9f5f20b45474fad8f2e26a27d5c82b13593ea63f987f106223b2a7d3c65d13322ce27d2c2b50ee13e3e4c48a091f113e2e19c83ff01ae0d727aac1571f1e3e2c7aa8b0e9f47006c00b80449eab19e45388b0b1d3a2a7c7aa8af91f461c6c7cc4fa395c629c41d7886f083610744358f790c1e28dc4fd833913723e8c1ad835d04063e9c7d48fa5164d3ea6472890505560fb4055815c9f4f21bc20d841d146e27ec0c6817f030a0fb435382ab17e224145934fa390de106c20e83ff1f4526e63d88a39137208041af80c513d21ddc3b8852d0f361b6c03986590bd53e8e437841310d63e8c7d2cc0d0f722c045838f9b8f1e3e6a7d1cac5136e28dc4fd860f164e36cc5a588eb1f3e1b8c3bc878f129e2c1c0e5859f08d60c3c3fb4f9f9f3e2b8a7d0c79b0dc53e7e24684b7129e2b540e9859b1f3b012c2794f9b8e661b7a7aacb0b075e3a7454f886b1ef226dc3938f9307fe3d547ccc83316013e5e3cb8afa9f2b1df42cf87f09eb308443568cf50f7e3d627c9c2111b693a3e3bc848d0abe1b4c3938e8e9f2308443694f8f82ae3e2c5878f2d8cf23cb27c6cb070f662c02777c3a11ddd253e4db8a370d4a1aa42a28061129e194a7c5cf87134228847c4c8610cba38f27c3c65710c13e164198a829f071ad45954f818c76159a7bfc7970dc53df61088ef09ef719243228b4a9ef30ebc79ac3391e693dde1af8f75904217343674f7390421b327b8c7b316653dbe101820d16b13db631985b718c93dae3188cde9ed31cd43704f678b7216ec5a34f658c8a3d027b1cabd0e6a2afa7b0c5b70c662d927afc77919413d762e288ac9eb708443568cf5181a3d663678b270a962d2a7abc35f018a179c67b86311042185a7aac2110d5a33d43d986cf0a963b8c3c5806112bd3d4e51589ef16993d461088cf69e9f1cc45664cf78d9e33dc1af4f4d8b86209a7a5c1d30d553d2611e823916553d1e2c886a29e8b36cc4954f438c6a3d062cd86a29e7f072c2354f3d84021b7a79dc48d1e731b8436e82e104593cde62985ac9e6b0ff4106835a934b09dc13a81e70495217649a892a8a771e5c29d8dd310b914ee3d6885e82af3b5c29d89a517522b8c5778a8913f628dc58785b502ad3bbe4168a9e82af18cc2e9861710de03540ab8eee9e6716d42fb4f318c66174a797c63319bd269629d8ed7134a2ea45878f2d905a3a7454f4f2b88322d8a792c3d710953c861d08b629e3710641c14f0796c22a6a4d2c5c70a761ae476b89a515de2a245858a71161e16f419c86b7104d269678d89a51e0d3c5e25b8ad6934b3c5c76b89a51e492896258848a934b1ae478f89a50b8e1ade1d78baf10de) (q (ReplayFast.packedGroup 6 0x29bc5328a610762035444c8a6d1f160d7435183fd1d953b36437841b083a0eb47668ae3133e287c4f18ae115723de444c8adf18fe3f32766c3ad10de106c20e905716162b0c44c8f3502363b3282cc20306bd415e8268eef20a931fe19c83ff18fd415606a83ad06723de45d7835f04063f0401d8039024d41460ab905114e219e4435905394c2226453687b31a3541460ab867910de21ac20e841b0f62414c5718a211342287c4f18ab911322b7c3dc8db311d64142829cee310d6413c585900d9586226458287b32019414619c86a503a605ec1ff817d16723f4c1f6504f90de106c20e83af1ef2412c5d78ee10d4a1a8c4fd89db03a6226447689f30b3e2d2a826c09d01321aaa825c3af1f15412652b8a471132294a823c40310a60b241f44f298f763ca2822c41d08362c9a786c595099213c2785c6a50d46074c2a38efe82af3c2c5458f0d02ad40fe5f8857709e140f63c389e09e370cfc78d4493984e29d20abcf0b150e055c545849314fa282c4e7898b14b640fc33c8e9d10de21ac6c78a75083a106c3d890430c9641145938b4b0806214c3bc87870f060b3c169903d15022a14761877114f627a43a486dea08b2a2c6068f84a08721bc20d841d10aa21443518eef0806151c5a650418c023fca81fca41092629f450589cf141a262c4c6903f0c96193433c8e9d10de21ac53a841d08361ec453c83c11fc22d2c161840310a61de43c3878315022a143b889e90dc61b7c75d84b70e66076c075805914f635066a08a82a07f282c4e7898b10aa214420184050cf221bc20e841b1e9540f638487270e622a046048a7aa077153c2d6449394b6124c7868a86a067283400b801b003225c2786cbe508323c32249c64710aa21447778403080a29e42498be49e973bbc6d9900711d6151c7a544938ef2191c50589cf13160f8c209841d08362c9c5a584930f02151c2a58a850d461aac2e88869039620842dd8eed08d60794195832505821dc43e38a830e363d243784f0b82ae3c2c81990399d8234a2819cf0b02ae40d481983a11e16055c81c90151de940e681983af02ae3c2c81b4e358c8e38d281bced11a5140ce7858157206640d680a8a66a0673c2c0ab9031202a3f6e4d18a231fb53bce7718eef0d4a36cc0c28ef2a06340547ee502f8332053a816ca9710662bca7eeca2313463f724dfcadd0f662b7a007c51f128601844df800ea0573e6456c90158c6e34a2785cf0b14e640541d083af203b2a844168b0ca02b3c2c539860f02ae407480a40b1835202c40ae50158802397c51d89bb1a52192c79a88c5121636d4101833907d60fa480a8fe6a05334a4200833906ba031479a8ae51f262bec72f8a3b137618c432585eb118212dc46c83eb15ae3f9c05581a90342036c0258128a03b3c2c80e8156a04f1c24370501d94e6183c2008d291cbe192c80e5025905a2a82811c1af034a04a2810c1b30cee2c9a80fc6ad0e221b3a80eca3b13760ce46da8f3504062314485901b07da06ac7f34ff19a52397c318864b08022b947c98afb067228ec4ff89bb1b6a3cd41ae82031182231406288d9121617ac24684b715ae1cc480e80db1fe2012c277847f08fa209a80ec0ab07da406e17682aa9e173c2c5f25019803225627e8c4011a52214c32583391b6a0fa443682d31fa1405e00c89c4985f30bc4c7501580f20aaa78acf1501b5404e50f899f0c1e2b841d78fdb867210046948e5f07d621bc325867f1fcd3c2e7ed815708323c2c52e9013105a29ba7a0c64b1e810b160f482c50555404e3078ff7073e0ec420d841d14ca404633c84011a52214c325886b0ef2397c51f867914c2272c4c489871412281c3d88fe116960b0c3c1878714da29a43b787710a5a27a403986df03b603ac399874914d601645318d419a823772805c577021317f42fb80b502113fde4e58987140e106c20e833908023fdc6948e5f10a636d41ae864b05a6031c33c8b4b116631dc462886b164e23a4468895d0f7205743c483ed04160aaa7fbc9cb130e281c2008d291cbe214c6da864b05a6401a785cfdb02ae3fdc8058f0b08320eb41cf882d1486180c425882b153219e420c83ad1486180c2008d2910a618c43bc85e310d61ec43d98a9b0ede2c943a387530a5a12f2807c0a90b8217e2803cb4b200e2c9a785c4191e1540364198afea017055c7ed8ff7075e2b841d6839f162140264768b2703a63f962ca86a89623106454e8a550cf228cc4fb8a351366106c20e84130c1e0ce420083e31b1e3f84694885310d63f94318864b0ef21ec45a582c90f0e0fb457b815102ba2c44314862d014e1dc42c289c503fa0aec1ce810f00313fde7fc84191fee20b450750078cfa3bbc5f890058c963c0435450038052009c4b98126a00320b44158a989fff14b42d64ffd896e1b927fccd290c623fe47fb4ffb8bce2b827fcc339080228cc50f8f93144e025c04e835d018a17ac24684b714361cc42794ff786722eb43078fdd9a52192c72f841b083a0ce42008db51e6a3f9c10188c51fba0fb27f5c41b083a3faa7fac03f007617f27f9c4b70bc53fc66da8f351fdf080c5a04fed8b8202c42fc4feb9e6a2d2c593867d1fc13fa625885e29fcf0ce479a835d116602ac474815c9fc323b47f08b269fcb23a447188c311d63f8e33e8fe197e2074c3544fdf834a1a927eec90b0555) (ReplayFast.packedGroup 6 0x41de32b88c6a0eb0ba413a4f5784220d7c06290731eae2bc2839c6570bcd41c62a48f90a0df06bc05d506d918e2bea0fac1f5055541ae3c087f0a07f1b7c371874d09753ed64198adc80ef01dc81f86791f6941a625b85e8a0cf16fc2fb503f8cf240fa832c3130f061fca81fc077207e055a831c09d1d9541864ae8788a07f3a74435889b207e1ecc80050539dc634ec354505190421b3a824c4011a52397c429864b0f0e31da81fce9d206f20b454d5035829605340cb81dea0631314799501388fe1352808c76f10b6189a806c1cf1699402e2be85ae9fd716847ce4fd195821ecc4158abe962320cc55f46b78d6e189a03bc0771fa23fac7e88077162240da7fcc4b71fef1d247eec78f0db92c467e8807714de3f741d6839f0cf22c444374fdd9fba3fae7cc8ae09fbb29bc80590369fb722a48224fd180ee3f441d78fdb1f3229927edcfd1075e01dc81a83af0cf20ec41cf886f083610748084fd180ee3f6c81a89cb130e281c3078ff710de2fa433f8e5f1fa13f6e03b8f991fb63f7480a901315b13f768158f991ff13f6e03b8feb0ce6402c7ee8fdaa017171c7fc8be49fd7171c4378ff920613f863718f9f93d21dd27adc9e90dbd3c4e32480d7195d3bce2468f7e919f18e44674ee98c62374c1618ecd8d4a1a8c0d181d30b3e3bfa758c5a119be062435449b9896e18324a7c727191a3e42467c1550c2d14fe30b853f0c3901de0ab83e30cf221ac03b8b0b201a3ada135c51f0c3901de33c80770b8e09ac4fd8a37136e29c44dc8f13075e28dc4fd886f083610744358e9d1ef23bcc4a781d311d6233c8058db2937309ac53883af02ae22744db8a3713f619e403b85c71ef231fc4dc8aef1dd221ac437873100963d0c7f049b994e20ebc63f85c71ef2183c74e8a9f136e28dc4fd886f08361074435833910662c0438d8c0d1eb641144618af9169623c43c78f9f13721b8a135c67910d63a740ab826b20a6297235bc1c10c5909ae03b867902ae1adc1358ecd02ae01dc33c86b704d63ac2789c3af10de106c20e8ef31fd618d43528eef1a753ac64378f13075e106c20e8e9d175e3bcc7718feb1d62230c47881d3205b1aa42a286a49d6321ac2bb8bf303a623ac467810884d709ac7898eb10d253fd6398804b207d3f362a486a29e6b14d44e84eb18cae0ebc437886b06723ac42bb8bf30bfa04741af821110c61e44784c8c715e93ac632b8ee3075e31fc5d78f79023641145a58eb120a21834398859b0bc612347ce4eb18cae0ebc63f8baf1ef2106c20e88c7209109ae1d78baf1ef221ac4378e9d0e5a1ee43d986931fea3b8c63f841b083a41147658b4b0d4615343fb8ee318fe411419c826b018a3ac2135c35f040609ac09380fb115216fc413847f0bed3ac67719045169614e432b811b0bd63ac481646b7875e19e443780770b8e0ce40ab8f351f9a3b3483085bd104e1adc5d785f70bf208447844ecd875e3fd45d78f791dc63b3282bc51d0edd3f361d7886f083621ac0ab8f79175e31fc7718fcd20c2418c8288731009640fc7a19056a0c7171c2738ee8a0c32aec44c8aea9dd33b8c437841d10d60ce42de88270bee1adc35786e91dd13f361d78c7f175e3de4435886f0e5a1ee47fa8ee30836107476590450d462d2c31886350a9215347c888c715cd3cd61d7886b10de3a741f186570c4e18a47e6811b1ef22ebc63f8f3520ba17ac243855120c21cb43dc87b31fea40b62468ee30836107476590450d462d2c2a69063096e3e448165063918e12f2830cf1310de046c82e85eb1dc60ebc63f8baf1ef2106c20e886b0672183425b90490aee2fcc2fe811d06be0844431879115e9412603f89692092417c57a8f590f81417e3c88862a0931c9c8248af4a0bb064c05f80f0a0931c9c38488990f22302455e4fe1a07e3c9a7e6cee3075e3fd47e68baf1ef23b3643587b910de106c20e8ecc9f9b0ebc437841b083a21ac1f190491fea3de45d78f350c0241443988ef31fd63f847e6859b11d61a8c6d985490aee13b2779c86f0836107419c83ff1c9e3bcc1ae4fcd9696074c2cd86a89d9b3b344618e4f11e23f3282dc7f10fea0b3c18a4f1393e622644ed4039807e00e478989dea0af2d2c4879045062e00f413a5055951e226454d5051956e2264568504f88323dbe11f8ed49e6b195c6c085e70c52064c05f817501022ce44314e4f8672393a770c631118d3b36437841b083a21ac3dc88c311e20ce47e68ef307fe0d7203bc1571d9a19e403b8a7114c22264536886b0f6629ac74e883314b901de437841b083a21ac3188ee1075a01dc571899f143e278c5708ab91ef2226456f872d0f7231fc5938b4b0a9a15244638f9115b5231e3cb886280ef0eb4437841b083a21ac324864500ee2c2c4d989f714662b0c44c8b050f723cd203bc0d5075a21bc20d841d06723de45d7835f1dc608441019055118a01dc6068f6f118d3b86437841b083a21ac19c8ee115c6267c50f89e315c22ae41d7889915be1ee446188f11ef23f34727c3ff1c9d3f360e98ecb0d513b864358e9d0c923b84585900d15393b86437841b083a21ac74e83af1ef22ebc7718ee113f6274c4ed889913e620cc3d989ee9e6b2c9c79a8f7a9d9b055c1f18fcd0cf23a7475b8a5d1526283c766904e9f9b0ce40ab90510cf221bc20e841b1d9a29c450389871396))))) (q (q (q (ReplayFast.packedGroup 6 0x42542135191899a26728c7c9910f6244ac0cf882112fe00d40188015002600940088033105220bc4e2896d0b8216d42de85bf13aa254c2f586570c62272442887790dc626a438686ef0de2134c596518d802a004c0088691230d44ae3f0912aa31700c4019836ea3130e7c1d286971319461e2de8952a30b0bfc19851838e8a25d26ebc41d1bad46061d88c60978f1ee45e3517f8a861514659517d831e062c657517b8d162f7a8bcc25506420c328bbc30f0b221fda8bac40110a545ce1298433073945c63b583f6a2df2d2c8b6cb2722d7107c603886ca2d33bbc435886f229725fc4bb802510d20bd46c7914b0d49459e15e8770a2cb005400980110c62191c8b1cd8113a945862de85b522bf254c4ea915d8cae17aa8add15110a145662e48826a2af209c8aac6c50ba9454e2e7835ea2a3209c36085d0a29f0d7c36485d8a29b0744355514b834a2d328a2c02f006645128a4c72704221b328a3c1c703820fda8a2c32d054d450e3c786e2a2831abc3588b46a27f08441af513d906226f289dc7b30fe544e641085d4a26f1d044d65135829e052c0db81dea2671e443b75131806a00bc035900b8a2e402c28d512f8b6a2d92896c23f12b144ae3ef8092a2531bcc07f8f48a24f1dec011512581ae448e24f8497168144862da8b60a23f1614316511d837e112a88dc7d9135944663cd879900e5445e11f86b3070a0414456511581da0daa889c4d109a62caa888c16b0c59443e4168aa1066e20ac581839f158e0f5c1ea8a5914e644360808d18a21703542ea5109890a1392883c6771bb5441659685bf0bf5440e1ea8ac6a20306bc70c50ff84521b7a87ec82306b52cfe1058b3ea1f7101c87cc78710a543de358833b104d43d601f8b4b21dd43ce200835ca1e30f241b450ef8aea06cc59350ed87060bc41c244c78b7e131c2fd50eb818e0cf41ae50e98032006c02150e78d0e30327c9c3af1f25439601880350bd9438e24685e2a1c312e46a450df813a025c2798a1aa1bb16dc30b50db8656206a86cc5bf104d435e26a85faa1ab1c7c53450d383da085a868c77b0fe1433e2a69061918a4182866c6410c863c9a865ce9d153543263188d28a18f16d453250c589f2121425e50c3a1622c9a455c0f9115543062668ac8a17f123485ec0c50ba942ee1088272a173027404d87f4a16f106c84b4bd78f562f5a7ebcfd70422289a85aca2d216720cc5084fb59f6a2a4a858cf55104d3eb601980351f5a1b8a857c83315f942b601980351efd42ae01f803b0bf542a66d990a7916e013a852c277214709cc1738316a14301844a4509f893e1df47c8463b893218ec2e8509d90662a7a84dc4cd21331bbc41085f69e1f056454586791e1d425e3dd886ca12b3fc48488c772127192c3c08850a1231934847c40510a93c3e0ac81571e1e2a2a806c5a119be3d04354864d2019423646988c0a117363c7a08c769fe3100c6a0c78310a5055e7f8884d02b22a2c0ab889f113a19e443786791a81422616988529a83106453a841b083a1f945438a0b139e28344c5898d14b6422c27380591b1e410c4358f410c8e1ec453e90891482401c1e082c30806214c3bc878715021dc44f486df1d761ccc07581db1a8142264c58a0b0e62273c6c790430c8e3d04435804b1fea41148448f271c8a100c26688530bee13bc3c385bf0949422e4358a7b1416273c4c58d8f2086192c3238a7d21161ef4793840310a61de43c38d651501422e20c8f8514e9422620d841d18b9421e4b587c09fe305645448a8b02ae2f9453c8899150a19e420c8a751fe221aa842c6b504721bc2841c7970e6e3d6e7ad8770a0fb178c814c487204b154425e4ff18f663e127f5c6291ce741742f5415982ae01dc53981591fe22c3473983a1204939ce5398e7314022bea739ce731f322b92739ca73158e3fc4586889b16123fc45868b970402100419c835d018a39cc56b872f1a5218c481486030bd63fac52c50298c62179a739c74d1ce53fc669483af1f3218dc7f8902882b301dc0ab8b0f02b241de44b8ac69eaf13342764ef1917623020acc07714e628ec4ff89bb161a0ebc0ac8ae51eae3bc457d504b8d46069c3554f5780ee2c3c0ab8cf7209539867308f56a09701dc587815914e62c34572904b1ef20ce40ab90770c62216c5398b090e5a1ae451d89bb0b6a209c2e88479091a1b8c4f487710f6241e446088c511a62574251878d190941e62cf854b0fe141de4638b0e9eaf1b8c36f87fd0e923c7659284ba9dd316dc2e8415980ee2c3c0ab815919ef2264563494f898e419a0acc077161e29cc586815919ee2bec4a786571dad33de83b8ed682b301dc5868a73075e2c243968b0f0b8e27fc4dd833920fa29647748afb04223e4c1af83ff018a41e4578894f0c62337c56b86011eae33dc0ac86af0d623c72840d00f1e393ba603b8b0920ee2bc446389bd147a28ec4dd85bd119e3ba42fc507f818a17aa83ec07714e62c341d78b090e5a3de458789ff13760ce463f907d15f608441af894f0c621a9435181cf0246418c1888276929f0ebc19c821106be03144a7507d80ee29cc5848b0d075e3de4587907d137628ec63f8339118e18c435185990b3e01844a185bd0bee209c309847f0a3d41f6587907715e13fae24684b71fd62b5a83dc6ad160541e632b894f991e253a5b7c20116dd) (ReplayFast.packedGroup 6 0x3e44357916f23123b0c24e84eb03a61aac35486730ca5462649588b7009e035425051878022004c00a89c904220e9419b897f12ee00941af835b22de461c8a488210d621abc5a380ab019e02a44ea90ed225a36cc4a9867310d615cc30e5187831600440098015139225fc012877905aa104448e88c50efa26c4635c89910bd024e1088727074a0cdc1f1897f004a43ec1af835b081245845a58c771182243c47188d322de024c06a80c702b631ac41091490d9e1dec23b84a11d86233418b516f88420e0c0d8886ea2c31e147c88f4b8a922142049c2110e4e024c7a551518156056a7a5c3a521f6009419b835b081225fc4288785118223641af897722a2036c05490ed1e9545467ba915081270e9410883370e4e0d6c204835f21f625fc4bb8025109e45247c886b10d5e15245a380a921da401a034c06922ca024a635c33712ee009441390f70d5e2d1c07c8c6a9a83101c6a0515f8842384e07e83828b2f1cac4bf8977004a21ac43687f10366107c2cb859d1699382e7058384812701a40d489bd1322384c1d2833712fe25dc012885510a2397c6ec8eef080e1de404989a90f0a45ba709c035002a004c00880330046342c4d48cd19c262142049c03500661d2c372406984ca26447f381a9137a00540098011139201a44b7809313620bde44c8cd081270044009801513920f8c01a80310126275417b912d12a632547af512d806a00c48ae4f5f8ce621bc30b8413182b05441fa42f7802a004c0088d810cae461a049c3a5066e25fc01280d518c20d7c168809305ee1924322806a85ef37641688eef05ee22dc48c86fd03a2104237ec6ab0256168402842f792fe25dc0128f671b66079c0f4841f119a301c17b409381aa25fc0128c650baa063c2a4806b882222cc48d4069802a004c00883d322be008c0d489bd1fce26441d28337106e25fc0348031005e0094019912d028a052c0e581d900d60c3c22d832108c60fd40498ba902ee159429989a90e3e1bf41518c1512da1d6c35687b317f21bbc30089a10cf213445bc8cbc982b1d143ed899d1ebe1dba37ec30f006a00bc00a801300220a1413187db0ede1de43fb85910b4225d426d851480d70054009801122be008c7f3899100d200bc0358033053a0a9c11a838108260fd41f981770602024c13185330e8a1f6c37e899d0b6630542c7515f9fce00bc0098033065a4514620829d0e7e10b41314c4191323102896cfe713220e9419b801101ee0e0c20983f5037a04627f3c9910352265461389bc9d5719e400a8013002220ac666896c9d27106419f8b66924b00c4017801107ae053c0a581d902311f3e3278850884f08dc15541a98f9e06a42138431087210ec04980131d5d109e0088013002a109c4e48991035219b401a803122ca462c3518971066e3f9c4aa89250d221a3c04982e51d2616d44ea85eb0c420fd2749c01300220054417896d231625c4336912c924b00440098015139245944bb802512a63aac2de89a1104e456c27485f6884f004c0088015035219b44c8842712de040401a8031002a004c0088b61197a457a213c013002200548c58971132206a43368035006220bc4b68ea71d262494213809305ca4584896515f8b7a457a896c33712fe25dc01285f90bee041c08291131be71ad441344278026004400a888f0cda01a4018802f00d60764348918d028e31a42138974924b223c3368069006a00bc00a801300d600442bf868f12a616f463489750a26109e300866510c106a63e78991006200bc00a8013002200cc8c58971066e06a44448413087210ec41489c5105e04648c4896d04c60e041c1823f020226244c283d3053a116c0a241a98026004400a918b12e20cdc433897f12ee00c4017888f1122224c4e489c50046462462681a91fce2554417896d22ca0fcc15e89251b82109c07b810702022614300899d19be16842f886ab2326072c70c814507020f4c896442792fe25dc1c18fdf084e38642698df29fbf19ec7ef49258022004c00a89c900d201ac4d0866b0b6a31948ca8093166e254c492866f2257041c2fc4fe7802a004c0088f991a5227543188d80835300540098011111e272419b897f005e009401984130862116422e83810706265411a84011a52424414e83eb0c9618dc4ac81a91fcd1f3e3e7918b1319446e19f83849e1722cc48d840a8f9f00540098011132244ac8c78829138a023401780331e161c2462689b10f9e25b4131871b13120cb41504c4d8e1200d4019871f18993c2e0098015002220a44e283a5066e10ec0cf87b112fe25dc034802500d6446c4d08877233218c43328c6516ae1a444c281d9105e25b470d919b1e1607228cdce1b03b2067c4bf8977006200bc00a8013004a00440de8171028a26541e98959047e1bd476a84152225466600980150022465443089c8a32f1a443135195833e005400980110c8e3e646328955124a1a440b88628924b004c00a801112a619bc492511b9052067c3d88dc12236464e4bf80251c36464c4c28601133a426c26686770bf61bbc37a86b316f1464e0098015002227141d2833712fe25dc012811b02022d8430690ed070a17ec33b84e7047e444c6d980c7116e01440934f0b81ee43b488985fa924b004400a801312fe009473f8d8f10aa214416a8f0a884f25fc4bb802521da0e0c4618db3124a)) (q (ReplayFast.packedGroup 6 0x444e286ad12e225648a482110e1a01a41b9897f12ee00cc4ca89890de221b44cec23d181526263d98988932b00d44d480150026004416a90fb06c6272406a912c931325fc4bb87bf164e247c01a89a90422407c2a580251eb21e2c34bc40901a20d8a019c8671e1d00be01a89a900d200540098011133220c44198697137a25b44b886ad005e104c2158995067221bc41385b50be236044ea402f802a00440098069106625b401a89a9105a2714386869712e220c44de8999006626244d88899005e27248b289590cf243ec8b0916893130054008801300d220cc4b688311a1226f2019c0150022004c034883312da20b44e2869712e220c44de8999006627244ce8989005e467a4cec035135233f467a4033802a00440098069106625b401a89a9105a271434b8971106226f44cc8d09136200bc4ac8cf5189a1de407b91a1073900be01a89a9005e00cc8a2832d133a0a742668dca989b01a441889bd002a0044009883312da20b44e28fcf0d2e25c40188c4d1a124672626c0130022005434b897100d220cc4b68035135200c45008831137a0dcc4bf8977047a468c3768c4d10d9468e00a8011002601a4419896d106226f44bf8977004a17ec2fe85bf0d1a17047a451a180263f9a8a2c7572289467e6848022a33b00d44d4872712fe0094108916121f6397c13888c512220c5c17582e910d944b689689d4a27b18f42e850c988d21194408889c9b03005400980111aba254c8968d81219227226aec5bd1ab9439624886af0d9d372e11a8dcc9b53164428a4d5d8d0617e24dac8b7009926164128c6486cf16f433785f88063266400a8013002235744b68015002600441b389d51b9627141cf869712e20ec44c283af131200d44d4802f00661c3435680310c0226d44ce832d099a36a414e403180220054009836713aa372c4e2839f0d2e25c41d8898500d200c4017814f21ca072c318913d0d4926d600a80130022271401a89a90d5a1c34373802f006618044ce875b099a36a4151436780d20d9c41689b4a337191c659436786ce266289ec67922790d9e1cf801300220054019803106ce25c41d78989006a26a4034897f12ee00948ce8833233625b44118825067a0cec1a5834d0e1a2e4436785d30a9a125c3238649115a27244608c410efe008a8cec069082610dc5f289bca33700d44d480150022004c034883312da466635691958b6a209a8c9c64710a926b641989aca32316d42fd518f8d661ad445651778c4e450e2c6876ea15b06940d3886ea04f0bf41994fe784ba0c247f34035806a26d46e5c82d00d100d601a89ad1abb20cc0344035806a26624d0c33d104d00d601a9143136100d60098011002a372c4d08959204e01a401a803310621b8c4de87790f661fc47878d5c9b9701a4018803307720db26aec7b31aba0c443f94d5d80d20dcc4bf897710da2fc4626c86b0366302a4d0c035002a004c0088033134242b437189c90ef234cc6c049a19b961d4441b89a10c0e004c00880151aba25b44e891930046313403483bf006200bc8c78985029603dc8bb85b5232217ea8c7c015002600448c7897118de42b48b289c8a32701a41df874b228945de01a802f00661d4437282a70a361de48bb518f80d200c4019918d87760db26aec035006635728c5c343231316ec41351878d5615ac2d15163893a44e46365143806a00cc8a1514b8c7a215289bc5b70c7a174a034c069133144c62d087f49fdf23ec10b4fe786021dc27d6c30b08a52d4615e8b509ed3041c1c14eab841a3fba6e0c68b099217da4c8c6af115924960a5814f0e5306dc08c4597857a0fea0d4c66f16c101a60088013002a165c4e48069136a06a44de8991006a00c4394892512de17a44c689a09a7b035489f47298e522614301860513423aac4ce47298cf200540098011020226344ea912d1a7a254a2cbc0130022005403489b5035226f42cb89d51b02004c0088015006639bc4b88dc10cf217fc4ce86311e823bbc42a8be5194a101c8a545978026004400a803300d226d473789711322165c4d4872912de0e8c06a8f69133a3eb43a78959009604040934fad9ed2171c00a8033170d3eae11f8b8a9ed300d4019874d0dc1263633c91208e53165c4d48069136a06a44de87290c0a26742da8679006a00cc6348f6913591ca603489251369165e0098011002a00cc03489b51cde25c40d489bd132226344c283d71f56267439489890b2e008c7d3c6471a151ca624e833712fe25dc01283a104221ca45c9913f1f221ac435780d7019e3e9a7d5c3d7002a004c00886051b3e008c8988d09226d367e44d8753109526364c88013002200540198069136a39bc4b881a9137a3eac68489b1012626241ea85978eaa4512049c0d51b3d01a6018803300d20dbc4c64069932206a44de8fe7002a004c008806912b2024c4d48fad13920e9419b897f12ee00d400a8013004a0044019916f230e26b437087370e661b8c4ce80230ef2350442888530c6210242cb87b9180e2c9c5a5864f22c5461e1d29027066e25fc01a8015002600940088033047e0e0420f86e30ef21e3c42888530046102420387b30fe221ac37a854521e9409e01a8033204d3eb600a8013002225640498fad1351024e1f18093230e252c48c88eb04221c9c1d2833706be0d6c0c5841100be0b3416a82772292) (q (ReplayFast.packedGroup 6 0x27c04a8083010225f40429221140a051c06288331422041c082921d091a43a428984c50bee16d44358a210f761ee40768b27206625fc454521d818a020c0408085243a175451080ed206608449055221945a487e08090b2a43b270404a897d104216fc43586cf0f761ee41028b2aa43334dc9078679145228b4052809f00ce146428d84c5090a130412c85f70bfa209407b9219140a376c85952198142027c0418081010a051c0a680c501da40cc1af82111a02282212cc0a30142027c0418081010a0e7c6388a05029a053c05e811901da254412c9033054a0ebc504520f9a6e28b4052809f0e6e2eac28c8a21098a438e2da8e069a6f029404f92190cf2438c6a18a1d1a6e28842da85f7098a14643a48ce91461350e4e080a5014602544be84cd18d217f484c88210b8216fc3d887b30f7a21bc3798a31035e1e3c7a48d431031438e51490e30c621be49078a389a6f1b9c6a28749096e28c469b921b8f66426290cc6e7014a027c04287090e32482450e50e38cf2438a909c1af1aa1438e51488670102021434c921321c61c3435689c1012a25f436586cf0ef20b4c4318a39194a34246c787851f9e2f943df80611696252459381af215a485e6ee92158b461aa2909c0830102021451085b50bee34dc2468c5b0ba218cc3138ee4a4230bd4889520f8cf2270404a897d1b1e21446528fcf17ca1e1c3c287bf1fbe2d32906c0ed0bcd482e367882306bd482628c91090a35481e27284890edd48166848a30a40701fc4818246a40337342668a1d17f21d5c51851ff8146028423251fd8f3212bc3b7858b091547ee21591f903260fd28fcc3b906d547de1968816a3931ce48e44e6b904a39aa812cb25204947d60cd8c51003e03ca8f9c2bf0ee947c617a86790b9a16d40d785f70aee31728f7c8b512d547b633c886b0bee15dc26a51eb8c6e19cc30c51e9857a1f843b851e7857a0fcc1858770a12f0ba484b51e590a221543c0840518ed44a684c85f70bfa1ef441085bf0b8244a28f1c3cf07a201528f0c16b0339477e30480550a293d762e18f5ca3bb06440bb51db868a209a8ecc6731ac2174424f849d21ba21bc77786a303560bd459d4ee78c3a184c0d581831dcd475e2db8826a3ab17ac36d836e99271e1464951d39136474c23481d700e5474e44d832b08cd474620084070846237463b51cf9e821a8c3528595030e2d328e6ca110032005c00d89cca3972264196881ea3931cfc3d751c7805a00ac36951c5a3160d0445651c381ce03bc0bb511fa23e18a28e0ca050032006c00b896ea37f0cdc6c551bd8b3e19146c051bb87020e0c11f810114a146e62838c50a1d311cc8334011802243a25ebc01117ad446600891189c7b004471e4dbf802236fa7c4c0111f113e8e0088fa29d77004475d453b802214ea75ac0111d69022600880889d2f004474b4eb380223aca4fec01113f9021e008808680870044021408b8022022a022c0110089011e00880469ba700446e94c1180223042594c0111651315e0088c568f4f00443d34c5980223162624c0111891312e0088c4a96a700445a94b8980222e225aac01116a901ce00880729673004459c51b7832a0fda8dac82710a2397c23b864b0c8e24028d9c55f097946be30080f0a35b3e5463b51a98c02051a8d2c5510a6d451600880450086469444789c32352451400891a5111e02244e691ad12aa42348d791b113861dc43d88b32a3630b6416051afa3520da28d6d1a9234a223c4e1836906d600440438951211a218c0cd8dfd00220fd41f9817705b22d4a8d4d1a5111e270c1e483b908b2273461389552352423443151a980220fd40438951235206540bb83f316a646ae16c836ea3530044043819b01e6195c4a981770ce60fd474e8954a34f065c23551a5a11a217a8d1c19903b946860ca8176a33b0e9419b835a9b2f0f1c6cb508d80221e5c4b3895116721e743cf8791008e0104045908d0c6219845a9819b13aa13042d7895306d60dbc2db822f0526174428a849d12e94236008895116721de43cb879f0f22008c430908d111e27428c1c19b22d30dac1b783cf045d42364e889c3211a27141e5889710c245960cd836aa11b00440228043211a27341dc91459bfa0e72846c9670e3e4234896cc2712a9423684683c7045e0dbc0cd819310c211641fa508d8022259c022804106d60da4763819b0326080411789d510c20fd43698b9108ba12744b69183054938ee1f78dcb83de09226c0c6790d452cfe24f8497167d33f63e38706989b13444f0c521090526f62fd85750bf126665c889e1133126c611e8f7d0de126b607f85f9034e04924d4c20f133308145a04995866e262641889cc92ff082c19d835e92ef10dc034c3bf073900d6080812480631d54425402f8fba459a012c1bd0225004603489ad0022266200ac5bd0cde17da009ce3b0a25004600889bd106201a2008c035135200540098011005e01a41dc8971078225bc4bf8977004a26c4437886b05ea00c44a985bd1aba43dc2fb80ff01f6444a018c035135200540098011005e01a41e189c5077225c41e0896f077e256410886ad006245247e789b1203e152c4bf80251312265407f90ad1bba17f465e812509a21284068908c936300540098011005e01a41e183b900620efc1e0896f0d161a0c3468953131300d44d480150026) (ReplayFast.packedGroup 6 0x1ab43d98b9113ba1bc43f987f11f2a11cc17382cb04ce0c542d084a11262244291bcce5146a1c7c4e0809512fa20cc5088679020243a41d58b611e3a376c43581251042170473587b9039e48dc366520599ca28d45028a190d721be49198a310e3e34f436588210d5a28b44198a111b5719e45b04d598d72351637c88629a7b1ae437c8c8c99cb20ac6728a1d1a7a28845168679099a35143018a05105a376c5084283866e0a0a6a2cce50d72286469e8a211a8a219c04280810d32336405180a10106019c4168a110bc612f424386271dca16f48df8d591419351650c889b2409339669e8a21105628b46d58a310f6620b45088a2d0bfe33946a24d3da4a24a7c50c8083010202146848a3111364a841cf83cb07860f541eb90331422282450283371a794a8605180a119de11b294fca19014a028c3d887b31462226c40d881d0ef21d4c62f8a1ca53b191c428529b81060204042866d0ce63b949488628a53315342a386aaa52f32843e05295877a0da27f2c67d1fc94a4e9438232a52314d4941528f8d5a1bc2946c20106d14a2e0fc822ea5131dfc63b52878146027c15381f905494a1615382a503f208ca941c08100c64a0c00e82bf02e94a0e041806512a205cc16052818f761fd293fc263053949f63bc8b70a4f716f43418c68a4f341fc1ae52778c8619045a54e7d896239f293ac9c1012a302a939c2c10fc61dc2938c01d02e949be437926d835e17e2935c42b23fd49a605280a3014221443bc881b24a611aa933c259146949963288854a4c7193c24c85d0987b20b461e52618142027c031814f029a02f407a4d259a4a053292fc6dd0dc60a4c3b1525d8c26214428e87790edd496e3c78a28a4b303140a25257a2b6128a92ac8311479494e2098d7aa4a320ac516524f8f762d6a926c0ff0d1a17e2925c78310a6492616687f2a48f028c04f87090e261cb46874fd98af23f62922c22306dd490e3df886c987f123461f52418ef6416291fc63d1dd148f66748a3ca47703cc1b7456b8ad615e43f852398a6a189a7e5c7bb164d360e2da85f70bf2270404a897d0d5a11fc435886f0f761ee40d78b271eaa360c07d8fcaa46f2c9c0f388a898c31c945c94c1b8762318406a8c1aa46b073c352523391322182918c0df028948be32b8c62a45b029404f84b70a2948ae6598a20a45305cc1fc4d978146028404f8083073e05140868a1104c60ea41d28a091432365c506521f92fa025446089c1243e08e44564e01881238041b1521f938202544be88c118ee22b4468833b055a07da85ac5eb017e18a2859c0e10c1942860c290a10b4542c64a385a2a0b318f44284d378e2a3212691c1730c59345e05280a31a2d31ce05180a118e5328e31885d2987b028404f808124492f7e051809f04ae0f141524bab8e6e2eaa12ccd3704b242d249bc33b20b1096669b8a2d187a328c3998a310e72282412c80f7126e28744e080a1013e02544be8101020e0414502814d028e03146918679129e2f7c78e8b2a9a470ea46914f1d883e1eec4394d2381060204042834114320f2482c90329947096407b80a1013e020c0408085145219e44378f1d104a328c1bb8101140a28640a6814707920f4c0628d232065328e6518a109e3b34dc5168a290cf224dc50e825910de21ac17a81af138202546e08b272166360e4e0897d020a0dec8584ca39a6e20cc5164c3d926e287469b8a2d04b202146518a2912c219e46c18a2110d61ec478e8c3d09bd3c7607b80a1013e020c03387071066178c50884bd020200845028a1904b60f4c0a64d8381ee028404f85b5093a487a651c937143a34dc516825913820254041897d1b0628e4914867910de21ac20981af0f620bd4651877910a621440c78f1d144216d43278dc10bee2c9c2628b4b0e0e101c2018833141a285450c8e2b1cda096a78ecfe90cf2021426f87071066179c50881011d3a281450a80e11c562542651c0851e3a1b7436f84b109be1c1c0fc883312a2179c50880e119453c760338f1d0db948a66c18a39126e287405280a30c6221443bc867910d61ec440c921d1461489e24686dc9b071e5c69b8a2d04b203dc0418081010a1b7424692292066360c51092270bc2218a6c1c0a1013e16d42ea80c501aa360a914c6df0dba123407b80a1013e088c9148a210b6a487e2ea80c5028e487c50252298962254407392278bce41cc631425984b217345105225829e053405e8118998f123461f885084b3331c69b8a2d0cf217e42fe886b10de096471782351cd642ca12cc0a1013e02041cf8c7104b2281400f814d244720cc08c520f981e28c2663c937143a34dc5168cc70e6628c490785cd144248742f152218f2e28e2907d20f0cf217e290ec6311b41483e33c8d37145a331c2da8a2109621b543998a310e7224dc50e886b0f621dc49078f6b0bcd483e50480c5241e281490cc3b30096049a907c86701da03847878951057e2852663c709126e34dc0338a2912c219e443587b10bf232f44108a210bc6123425e8ceb164924de69b8a2d1382029404f897d09ce483c514867924321c243a2873d141228c466385fd0bf221ac26288210b8216fc3dc851309aa123449b86cf040a22a2663cd37145a483c90c87451412028404f80f7243a0e7c1d98cc6a43b03dc516873d14621d1450487090cf228a44e080a50142)))) (q (q (ReplayFast.packedGroup 6 0x33d4108901f0a961ab46548a05138202544be8e5f21f6342487b882718ee018419e8b47129211cc87286ef0f7a3d642d181cf0cfe1aa20acc08501060204455903300fa282467a821119ca28d480f854b195228141d886ad1362219c0ac882508ee0d6c1af82d501a2031c90f407d810a020c04088ab206628644e0809512fa01f46eb86fd193a31ec5088d59147241247658db29ab30efc05180a10cf221bc43584130f6611b444c8a3098f7339451a807d010a020c04088ab20660ce464e86ad104e286437e8ca9140a0ec463f8dd71382025420c8e9d16660e0c76a8673180e31ec593847711ca241436780b1058a0fba64eca1919ca28d403e86fd195228140428083010222ac81983b118fe375c19c8265138202545168c9d1422106474e8b3307063b543398c07164e35444728bb3016238ea64eca1919ca28d403e86fd1bae02140418081115640cc19c8ca9140a0ec435c89c10146027c04a806512fa0efc62a8c9d0e8a1cfc1008233143a28c41af90e503ca42dc0638b2a8dfb028c04f867d181a3a744358a2d14221ee462a873f146101f60428083010222ac8198ca9140a02544be8a150dfa28e472f90fb1ab201ec03e867d17d23bbc435864b0aee23144938ddb084535666728a35010a020c04088ab206632a450286fd147243ec72f8a19012a25f46c18785169635646878a109d971efc43682f1251d35661d889c1012a35626c1ce5f0762270404a897d10a2192c6878b4b1422356619b915f22d91bf6132808501060204455903319ca28d46548a050762286435c80a301421be46878a11066e457c6ac8d8308d6226451886fd018a03540638a211a7a420476587f321f247ae10982cd06b53b2e0428083010222ac819833719ca28d46548a050762457c4e0809512fa301c59385eb1eaa369a37ec085010602044559033066e339451a8ca9140a0ec48af89c1012a25f41af835d042634f484090f90fe61fdc6038ecb1aa2061c0c788bb0df943e64e08095119a379a840c5990f721fc26c1c6b90df2286422c88609ab3021404180812066343c508833701460284232841316cd343e05180a1077e4802654cca9144202140418081115640cc33c85b5197a2f944358be11a1e0dec0d782f5067249d2687c5b50cf202140418081115640cc4e0809517ca21ac41386ad1b0647c2654cca9073e3562654c085010602044559033195219e43008a1d129e47ac2e3811b1a1e43e48408a10a3d719e44e0809512fa209419e833b17ca21ac5f085f9115a0bd490950818cf202140418081115640cc50c88670d72028c050908123d6056450a920188561192840c0850106020481989c100ca25f4100823306b60d7c0f2818b210147ae6728a350146027c64e82a7053a28b411a9200a1f3343c0428083010222ac8198a190146028404f83371bd208041088a09053a08d41c09009882611926f4c3370146028404f835f018a119469781449a1f32a433c8ce5146a180450e894f0b8e046c0428083010222ac8198a19138202544be83d3078228245088211066e46741af818b201e036c46a88d7168e08dc1c0841f08424022654cce524cd24c64558ce5146a286435c80650e121c9c50483d3252632a2455ca19115628e44e0809512fa48cc325864d126228441dc926b142a20cc5168fcf17ca3c9c683c40321f131e66728a351432028c04f87090e4e1c346874931a466339451a88ab147224c4518871f0ef631e43d887f10d3621aa498c9311442339451a8a19014a028c04f8d070e121c9c3868725141228b450e83c7054a0dac12c87050bbe1452683ca1918f21ec48f5886d1412104c1e391fe98f302040418085115628e491986371dca18c44338d0718f234443134c798ed62f94209841918f1341e3b787711bd24a6c4378e9d0826341a919ca1919ca28d44558a3910a21de43bd87850f0e28c49348eef1ab20e7c22c83c7077228245088727246e48cc50a52379bb2270404a897d21222ccc19f8c77180e36ca6acca19014602849024cbb82ea18a2498cce5146a22ac51c86471a1628c403380630b8e19ac50c80a1126232ec5088d59184a282439388510ef248ce1f983f51bd21dbc8f5c7b10f8e338c5164de982a2020c04080850a3a47ac9488ee49ab3020c0408085082621b443787b10cda19cc772862907e237a44284cbb877249aa498c06700c622ac2e3866b1472191c50a8e2d1a1628c450c89c1014a028c04a897d24d221448488779208620643b8929b1d2922ae35c86f910c624c451080a11432028c65d8465077228441e38a0908d62264518929f140a270404a806312fa22ac6ac820f040a0dbc07980bf07ea28545998dd7216e1ee47e04d5999ca28d450c80a3014232ec235889914621c7c3bc8b91145a1b4c455929f140a0dbc0629236915728643bc8ce5146a24c451080a1014632ec232839f08d62264518871f077228441e3929f140a1ae44e0809500ca25f4100822f0d9a07ec410882307e6376450a8b33083242dc3dc838311562c9a65dd29f140a339451a89311442286435c86f91ab21de4430923308b228c41b48cbb0e3e080436688210d5a175491b8a2ca53f286405180a1079248166fe846492632864498907f87924452498ca05143234f435c86f9246628c49028ce5146a171c38f8931145a123483f92369263) (ReplayFast.packedGroup 6 0x1b7437187510526181c9304c71911e31ca633c0f70b99315603e8a290146027c39c8c54941b283494e8a20944b03541d1835c941b01f45148a25146a319c041874f141a028c04f8cdd054a4a1c4168262944b020c0408063010a31c48198a251a66389c7728c8f01e241748ba8a1514322dac1fa866d082610c44378a3c991f289403e8a291a6617ac25b88370c1a179a512cc671a0201f45148a2518ce323c10e8951141a03846cb8201010a020c0408c712066028404f8145021a28446f48a18991f0214041808118e240cc5128a0d145a319c03e8a291382028c04f8095191e031407089511a020a9c14e87090e961d4411a824f1462287450885a1066e0e943f8835d070a0e042009100991f319c6808a0d145a319c03e8a290146028404f814f054e1804384874b143a28c426685a109da34cc6474cb981da0f341b64c7180fa28a46388c66944b01f451484b1106e319c69985e30bd6289411480ed0dc21d443064a2580fa28a42588d330bd6178c00f8a0d01060204031808501e218042718a250a3a27d477286370b7a2eae3378612941b20bc5d58a1518ce01f45149175141a31c67368a1897bf0f1c1b44bab947a2eac633807d14521ce405180a1013e020c040808518e220ac51a82590c1a2f7c50881191a020a9c0a282010452031481983a5183131c604080850d3221440418081010a18c431b8b6b1dc92eae633807d14521ce404a8083010225f40428d79175612dc9168a350c021b846af84c5140a08048198c711c0220bc51e867910a232945f288530bfa376c32582f5035e4742633c07d145228246338cb9145a331451a872d241d33165048c67197228b403e8a291af22874397920e997301f4514871b0e3a28d46bc8a1c98cf28244e0809512fa319c51a8cb9145a3314508823f0752336c379885310a2208c35a8d030c96193469cd1171181336e6628a11075208fc66d4d0385a20b341384cdb898a01f451489c1014a027c04a897d1cd6133450e84b70a2618045028b61020219ec1c2838710460d041a192110de1331603e8a29106228f433c8d43194a28743d984b71fee28c265cc8331972319c5048a11109a270405180a1012a25f443388511bb2192c3268cc514622274840924f164e2d2c18987f714321a6c66d4cc580fa303c5144c6798ce494403e8a291af228746818cc51461340e03e8a290e8e0294051883b1b45319e03e8a2918ce20ac5168d3914621d1c681884a9a7301f45148d79143a33162d08da50fe1319e420882918ce28c451e882b190334245164c6780fa36b451446f991363c9203ecd3d00f91a860fd822e80fb01f451e86f9198a1be43508a0500fa28f40418081010a28e463387e50ef6228c64090331c8e0f4c5048cf51a71391e37c8c670fca228c03e8a3d014602847238f5988621192747c6010a25391e0428083010232048198c6714721dec8ba8a1499031be463387e5114628e43bd86a1140a0f246404e3b886247fa633c6f900fa319c51e4d838c02179a6a2c49d0402176406283709a6303b42f54d1f9a6217aa68bc2bf0ee1319e68f8a308df328d43508a050146028437c8c6714320f242374cb781da0dba640c6a1140a214432391151441319e50c807d147a021404180812066320451c86a1140a32dc1e98c67141132de05180a108dd319e03e8a3d14023512448c3cd0c0203b445f46f98d721be443046fd8ef633d2350c89114721a84518807d147a020c04080851432224c68b86fd196e40ca37ec6a1146201f451e8a19112620a451a8c6700fa28f450c86a11462224c6398a150dfa28b405180a108de11ac5e283b9082628247b78a109ab336cc67cc4d3220d32de8ba8a151432224c63948918d4228c403e8cf914791a8650c8cb71472342c6ac807d147a224451a86fd145a1ab465b8a390ef61c2c365848d0c62191c51085eb018a1a841d58cc89ab31bf451686ad196e28e43bd870b0d96123403e8a3d1a7a28d450c8c671a1618c43238a210bd60314350c83114220404092869d0d422d842fe87f10dda39aa6a2cc73142934f603e8d9099cb223c4304cb780fa28f435c86f9198a2182654c60b0a2532760fc836898f7391c2e84c79804213024c8c33707092586941862883cf1ac40f386cc926347bc3e248ab818a0daa37eccb900fb1ae4051809f010602040428ce5146a22ac819807d0e121c9c3868c79126228245168a11140a31c419b810107060e142098419046a2854150815993b20fca03ec08501060204455903319ca28d404a897d195228141d8807d141208440ac8821104a4524367835b06be339c16a854b08ee034403088c51a7a24cc4888a3909421dec02590a31d8505660ac8a2d010a020c04088ab206601f4504821119ca28d44e0809512fa1bf451c8e5f21f6458487b88c112c2208c19e9149115a1dec8728a31196e28724b0c97d012a339451a8085010602044559033195228141d886fd147243ec72f807d1412458446090f7042227041af8827018e264237ec6b902b225846728a35010a020c04088ab206601f45048211195228141d8806500c61bf41af8ce7018a28844318e8f0bd51bf66728a35010a020c04088ab206601f450488231a7a45220acc08501060204455903300fa282435c8cf50ef205646a28a3882b305640428083010222ac819807d1412)) (q (ReplayFast.packedGroup 6 0x287403e8a2900c628243a880951442323c033409580fa28a44b08a1d00c628243a88a19010a020c04080652066028c04f8095147202945188259073e0e9465f82a5142228f412b8c8084b328640318a09012a28e412c86311bd1096603e8a2912c228743a880951472029451880850106020403290331382028c04f897d04b2284462a83bf248e28b45ba82a5147a08d43d986f10dea20842748c8f1b5a218a12cc07d1452258450e8751010a020c04080652066028c04f825904020a9c37083d3091a36545024259810a020c040806520660cdc4b08a1d0146028412c835f140a03141e98e1d1a5e119204ac07d1452258450e8751010a020c04080652066028c050809f141a191c3bc8095130a284419b8a15140a0f4c15382a5040208d41af80c5125e387250ac08501060204032903300fa28a406a8ce70bb2080424686e4930b0214041808100ca40cc6948d0f1429025632380850106020403290331a5231d450a4063812a018c6b14259810a020c04080652066055e4c28ce680cf258450e807d181228a2031c095143202945188063142a09940ab8c8f00fa28a436e80671761055e032883702ad029605280a31a7a226440f4063943231c404a825900fa28a44b08a1d191e231c36e8d6b00c509663f2809504ca019403e8a29010602143f18c8f1eb50256042808304ca258450e807d14521d2439b8095147a1f8c03e8a2912c2287403282590a0e323c6c4409580fa28a44b08a1d010a020c040806520660ebc39b8a2d1432028c0508831142208fc19b83810826025451c888f08d5025603e8a2912c228743a48a31010a020c040806520660ebc39b8a2d1062284419b823f070a0e040d78709138202544be8a0d0f0633243c08e19210a338472f8d3899930214041808100ca40cc19c8961143a01f451484011a523e641ae8631144203144a8c4b70bd5019650c807d14522544111806519b9254668a8961143a01f45148951095634c4032c07d1452258450e8737145a1d245188d01146a01946888a09075228446648831247934566808a3500ca344450483b3140a0ea4508839f0142027c08692309a2301941cf8961143a01f451480a3013e08a43a882a69993340451a806512c2287403e8a290cf228f465f8a39141a1de46888751199134466808a3500ca01f451490ff199328241d48cc89a0301f451489611a022872032c07d1452258450e80651a0328646ad8a3918e71d3468840659432340403e8a2912c2287468a808300ca35b43d88c8f0ee2351c25b86e304460b0421891ff18e60d9468f4d479ada1ec450c8d0100fa28a44b08a1d0e9228c468a8737145a323c3b887b70f6a1d4450489c1012a25f451085b51a8e284411f8d73079228145b081010cf617ec1c28d5109a21ba48e24d7380fa28a404180651c76318c1604d6d94323404384807d1452258450e8d150e6e28b43a88a09138202544be90851a8e284411f8ce10dea208c88b84d3070a0e040d781011aa2281420a83c91c7628526a3c0a301420ee421b84649a2b01f45148961143a1cdc3a48d731459340651a8a1912c2287403e8a291a0228f412c8d31096e12ac5108d470c1616d44a883c904463452680c07d1452340450c806719ca358e6888a3880cf01f45148961143a12dc031c48d00c6019c6d1866a9a8f28d45108a190142027c12c860b0792037c63381449a87106476a4d11941a1de44b08a1d00fa28a436e8d11096e288268ac07d14521b8485f836c9a2301f45148a0d0c8e1de49138cb298c7088c1b4496192c22862607c0c50bb125866478c0f00fa28a405280a312c21d1c44d881e92c3318c6078d151a86019c27384bb010a020c6a387e319b201f451480850ee2279468889609a8f20ac6074d43991e318c68a8c0f010602146a1889b1a8d350e68a8c0f18c6020c0428d431a8f35b45924d4380fa28a405280a31ac534564148c0e99bb01f45148c8f0dbd303e631848d146a303c66e8d471461337666e8a39141a1de460780a50146345266ecda5181f28f451a807d145233745188c0f145a1c646a14f25a15a473a723c6730c6e1a8a66ec5a11b5a37a451c8a0d0f021e0c33c8cdc9bd301f44638a289b5b18c46c04da598c612346d18c8f1761368e318922f245534564498d149a8f16843958d4709d9365e063835e9b23425c9404c6398c634c603e8a291a03323c36e4c6380fa28a43848c63146a1d1c39a8a31145a364426686792435318e273807d145220dc63187390e6628c468086d7105e28f412c86070c1a487469889e91a4f1bdc3b84d0180fa34045144c6380fa28a46318d018dc6323e03e8d011451318e6d1883709ce1d8c516870900fa28a41148c63191e350c51e4c8f810a020c0408d272065318e3848a2d099a368c51885a100fa28a441b84e70ec608a427882930dae08046cb8a3d199202140418081206620dc05180a1066e0d7c6318a39172e28547ac8a1898c701f451488c70c62318c32b86ab191e048c5024da3945a1334384807d14521f943a58d3d1412368c50883a91b2e1b8c100823f138225f437986f51042208c35a8fd91efa1f0c88b89649b4728b438492551b2f01f45148d438cf2350a69ec07d24b534063bc8a0d244133768bd89c1012a25f46c786a910d62d2c8568fca99b7007c0ba4cc593d21dc2647c07d1452) (q (ReplayFast.packedGroup 6 0x2c9a977c22925db0f1c1b852c380324b0a975c77b0d994ba6196873f05492d0e5c98b570bb22d0c2e852e78cba2604215817108ce11ac1e081dc8f531ea442f52e59036205417c82d70e960cba971c4a70a2a153c24552e1a54201ca96fc21b1ac54b761a38826a5b71fc496ccc3f09d94b5e11283709e33243418a415582aa3c6296ac30704b53ea662d85148f1b01844af878c8893397c6a08fa8888f111c2248084a5a7238c0ad52d187820e72967c25307394b36190829ca597043c1ce52c98a6a1dba963c3c500b2051a962c2fd10354b0e00b801b13854b0606489a8a57f23ec46052bd8a6a443a95dc017008d4ae63968a6aa56f22dc02852b58ac201ca959c19b01e50cce15282a305ba0cca958c36901e601b41174d7d876635f2957c2dd06614ab6111836ca55708ac1b452a985f60cc2952c561112e4a94235819900e64a9e16d83f2a54b158416f8073236e0be43c88330a5470f542338469064e066403952a181d20daa30dc63d0c354a7e408880305c54a6e314862702d64a4e2968072a523291c1d58a8e9a6318cc6985287843a1b82941c21b06d149de44b8dbea19b42dc93b90cd25031ee4343886aa19b10747f890cd1b66479293bd0b71fe221bc5f486891b662c9c93b91e4a4eb0154289526b85760062934c88f1b7d499e42f888f1e1d49861fc81bf02ed315e4468c56a4b70da41ed836ea4ab470c1b75251857e07fa62ec86d17d23172923c2b307e548f659c8862a46f1f2c3e68016a46703846c15231a46229a438d8af2a4631c343938a6aa3a72be43938a7080c7018c8e951e380c6478a8efc06323bd2f5e0318bd6a233018c88c4e3d80c638f26dfc0631b7d3e260318f889d77018c75d453b80c614ea75ac0631d693ace0318eb28033018c00c401780c6005a00dc0630035374e0318dd29823018c6084dd580c63752594c0631651315e0318c568f4f018c3d34c5980c63162624c0631891312e0318c4a96a7018c5a94b8980c62e2202ac06300a9015e03180569703018c5c0407380c601ca59cc063167148be16a8f0aa3430fe41f981bf234148b62dc85bb165948ae386821317220b541ad52218e7a1f4426d8706a43f2bbc5e58b0ea43b018c03e8017003600640238706a4371ab438686caa4271e443b9521180c6196432a8072a41f0b841b7501780c6006c80b4db780c61a3c3488db6a4033f2c4118384a3ff0b841b851fd81d247c61e4836aa3b316d42e986a5201e061408e81d301b2235c47651d18b9a19e42da8647194a21442e885d30d4a363c43788550a96047417a82d5200d471633c85b50c8e329472f86a518ca3bbc43790ad05ea28228d8c06316721dc280cc063003640628b9c19519b10e6e0e3839aa2db132c2ca84f0a2a3007c00e84c100e208ca889c6550c59443e3ba876f060a0b02880c0630032005c00d8954a1f3220c3b750ef86060b02870c82f157d42fe031865d1c79428e03188971f11427e018904990522a14545882b207b34245414ff780c612dc7f986dd0dc22dec2b082e100e53f2e11f871d0de500c61ea889b00613e8e0b28628819b2d2c45480cd02a602ea7adc01f02253d666b086330b6e1ecc8ec4cd9837a33627a9c3f10ee93d263568c6c9df70c2c18187709b5f1c946d74ecd82d60fe2761c2b70ee12dd63ab8b749d5f153c2ad876e9d130eac53a4e77847e090c10a4e618b3a126c2764e3b80a6182a6f4c61b0c2606b48a84dbb887610e48194da5867e209a6d1c1c3018536667a3881c9b2b15ec81d4d7988320cfc1c44d738216021a6b6c2d7065d358e12882a29ab721bc435861305ea15cc62e4d47890a313a69ec4cd0e1e300269dca77067e29d2698c66f0d4534be5578aab14be1bf45564d1f9556084452f4d159d122972688c1c30895343e3178627032a05d2680c06d0cd53376557877b1555336606081748023018c00b8010997f1ab465f4cc98d5a366265fc6ef0e221c2c5364b438b72082c5a14ca7990218bc3138195191f15643354c818af6153c2d74c7598b618bc31381950aba19aa639c0630032006c00b89c898e3139462ac5170a32155c2604c3d85fa0a925fac48d0a2d2ec602982a696eb014c1524b3f861201f6031807c947b38d44284a398e2239da274c82109d128d61a48a20806709940194077869201da333c063032601ca331c66300de199a518cee31d9928b641191c4945310248e84a2184ca3c3a4d4c02b135128760158b3e94331c6c6704a15807e444a508c78f1cc101de4338076941b00f47a445238a4647f2504c0991a7528164d58f5293831e8c87047238e46427a240c4811df526162c68eae92fb1cc476149618e2240f2497c03f21dd09be1df917284b320a488741f5859207d2052c30104dd028e0fd91b08143145c2be851a812b018c00c8017003625b2042c0631b750096060802481070384061408180c62fd203ec0191f45019657185cd161d018e0318a35010a020c0408065206601f404a8a050746329a04ac07d073e258450e8063146a181461e407d810a020c0408065206601f45148961143a018c51a8d7914421d3450c809507860f5c5088a05066e028451c8a0d0ef21b7c1008ce68143018c51a8a1919b2027e44b8860812b018c51a8a190146028404a8a39112e11ba04ac07d145225846398a1c80cf191c632406392c2) (ReplayFast.packedGroup 6 0x4e1e0479386a757040452253a19e1e4d1e5539345a65e1742994c88f189134462e88ab899b30ef41b6438b9ea633640e3861f268e0e2c59284478b1a006a1c5cf5319b2187c9a381c71a22484473285e10c42157425e850b0a0a111c994869908aa3a5c465858d0ee6030c05182d707160e5467d829d26814ca644389fc888f071c7328447130a1a62223c1c710fe221c34790db088e112a688cc4f0042261400d4cd99ea6157486293450a0e142c28293ab0cb2178432b9211095234449948cd924224e4c9d053a7953e4e966138b0ea73f1b3c57c4cd9a72620b466c5393811e02349d293931f49336644e8631273e0c2c2288e65274e005c46585330eba18bc19383bf19b2052c9dbcdef08dd4e9e4b393b31391399615a8e6500314e7e3188efb276d4ca690886570ea61cf43ab8835274e1f343e59329086a44048fc8f0ea6534e7c9d282b52652087c9dccf0f15454e9e45e8fa5274a4e7c219845722020dac78753a583864e92688cf53268a4eac25492110cae1784282855d218a18c49d38d11087610e49dad3b70fbe00649da53b7917a3e949dacc73002e259c9d9cd0b004534464189211110634429d8cac5275f2a8c42a93a3880229e2688cfa521f23bec311844b1a224e8a9d6c6ad1a554eae62d8c4f003e4d2a9d3cf53268a14142ae90c50f922c9426085e1242222f47d293a72753224c86d53a7888e3bec2258d11274b06fc9d1c0c3010d3dbe5598a9f16023dbc53853458aba130c81484bd0cb218bc00f9344a7433bec22a539f88a2227c962c30b25894e1e0488454a6974d2c317534d86564d729a5c195268b06fc0ba4f5388264d349c38f530db23bec9a284b126a24d2c9cf937f01164e6a9cfd34b1df62dac94d808b056e1dc417187ff27271bdc3f1534b910a4a6c15b88830ee14d167a98efb270e4d34209939f268a071c9bf934b09564e0a9a5d345038e3bec9cf934d08264dec3b7858d00364e6a9a2d39f1ea63bec9c3934d082648e45b586272696022c4e1937b0e6e1d2404a8bbf00453d4e9cf934526a24e1c9c98efb26fe4d342098f5309524e0a7a9d0291ea618b29cfd351270e4e4c77d84310d1e02129cecac127331dec55e5397a63e2c229c9d387269a48e45b5929b056e4e4c3b8925313854e4e9a6938716d648e421889d0a68b4e1c9a6841318b64d14691862727261dbc443858d00364e0a9c9c30b164a02229c3d387272612c49a693511df61b649cb898508264e649cdc01727054e669c99351270e4d3436c84b1110a4e5e77d84130c52189c733815102ea14cc4aa806d21de218c3b889c91106114422a9331184640ca9c9cefb269a12349c981c7130a4e5c4318c72a72f071c9cac0170036466c4ea53939df64d3424692392696399c43193929ccf399c00b539393aa466c4e45385a6f64e1425d5391a47227542da848d26254e1e77d934d270e4d449c79391002e447c2c69359271a40929c8c66d269a4e1c9a8939108264e4c2549380a72740a4316817500da443a9c8d34d270e4d44442938ea04b40943b7538f8c4e18a48149359271b141c2f3538b961a4d5c57f5389952e0eac527538798b64d149a38e79130a189a73ccc5b1cf218b29c2c071221d4e0e5e789c2a70321bc4e1537f802e1614691413382660a729becab1161a00cc537537b8aa2121c25d5379961e2c045df8b06a6ef038c0615375a006260a9b9d32f26e32d845224baf975e264a9b7c09108954db668f8a76a6d72a841d28a8aa6d3121426f4845a6ca206c422889ea6cf0f341b553658a0a155c2d65363802e008a9b0cb1715854d7e6418aa09cf3006c00b8e7909814d7644c881aa6b7080414e5359817e4ce29abcd0916094d5610f82e2a6a72bf45368a9b1f56294a9a8c1c726954d3e221844500314d368bb8efb0032071c77d8019269706fc314534994e62c3454583af14e62c0c5b18aa0a68f0c2c3b75345838e06fc31553439e1e2aca9a0cf0f267f2ad4556933d9a122aba99dd33101de087c0395339832605d28a1c58522854cde10d81fe993f2c0c64f8ad698470ce4611533583fe20c413051778a6645da999c5b515bd4cc61dc8368a65f16d4553532d8c8e2b6a22bc45908ae206a678ccf115154c9e9938b00a6571b3c57d4cf194e633c457d532983fe0e5c41a532793de2b748e28a82a64b0f3c9415323879e0da2990c679161d4c7e5398afb16061bf4545531d8cf22c2298dcad715ca4c666668b02a62f2bf42668ad0a62b466c57253138c8e1742988c36906de0f34079530f8aa247ca986c33716c54c2e428864715714c1e28192ff8aae12ea886c01b002e0654985910d07ea2552886d10d0c62005c00d807d00224c2c694839d13a20ee44b8510d833618c400b801b239a4c1c97f8955067e34a44e8897106d60f241e391c112b22d9c20c92c3105e443404a530b833618c400b801b26160e341b590331a52255421589d0a617066c31893070036005c8e692ff082625542258455067e34a44178971012a0dac5b183c720314c1e0ca83f5260e4b0c984c43101094c1e0ca806f07ea104c318801b10a221b43bc87b10ede14dc982c16b260737f41fa5301965a0e0297fc39f074a0dac4b852fd8f0a0b545a652fb80e614b475952f98ee23b3459452f7837a030408c52f5960218f457452f38e1a4a3a978c415082e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313c2608c5b00e21dd435b926b221d50561128368a827342454d53ff957e4fe66848ac0a7bb0dac149836ea04b3a945634391872239e69ee88628723051c2469025072239e42ae8c4f242212f4962832b0e7a4fe49ff94130ffa119c1dc8834a8274fe47d2808719f6503e16c8770a7ff313c908832b028e4ffc3fe846b08ce0f248d153ff989e48442f091aba3561dc273cd025091a39e435b852d18b640a496285070e7a4ffc3ff876d27f2179c07780e700e64d5404353ff9cf21adc814873d0a0e14b49628c5b204a12342f393f901de039c9f84e799cf24b143ab806f00e215449d493e2a7ef2ad45878a8b209f10041f64e79a04a413c3d887cd0f964b0c73c8bd3271d413e9fd873d0a0e0e4481293ff09661dc42f393fd0a662114a0082b105b2005c9618095220225644e28f0f266248344e68ec5209d211693587708723409424688450aba313c2f09211097a4b14282873d281e02349fb94130c461db49fc8391010e030c1b5811102160f821c8c21f03fe0db41c88260a8275044043816f0c5e07140615411856a1dd29fbc89f27ed503e44f93f70f9a48dc3e5801913a14fde740881a908b40949fb92c50eae01bc0388551097e4f8c31693fd0d6e3a7c00e92370ee60b042f3809106462112a06c16502de4fc69f88072a81708fc97953ff98b61dba9fbd02527f61cf428393f70966179c9ff94098f62501e6528ac6a7ff12349ff93f99e1e4fe2a02c7cd0109500e9fa8c72a80301cc16080e501114ffe07780e700e63e944e853fd8c4e4f9c31653fba0521d843e3876ea7ef130462d806f00e2189c9d4c62d1d3e007488750258f9240942ae8c4f242212f428293a9204a20c4562855d105e1f246279211258a1784246877105b20dbc9fb8ac2a7eb005c80c9101202e40cc4b393a31f2540963e48147166e409428293f51126222486d881b0d220c943b8801905814fde76e93f727f32aac52f936d203e2ab29fbcabd14c2280453c53f5a04a1d5c28285070f921dbc3b8852d18b6179c9f988791adb206c17c8d6ca7e718a49c78667017e4fc67d28086a7df039c4e853eda6b20dba812c7c920494fae6348aac9b732c046348ad49a7736e469d53e988322a4a9f3c1c126b14f965598419153d1ca60a789f90e52052a9f1d029097a4f862ae8626a7bf084454453dd8cae313a9edc32510354e4e00b8174866b41fc6f7846a828f051c2238334a18b337c55b4f5387960daa19ac335028e3d4c2ae93d9218a1b6439a903f242220a444350c59ea6157419a93d9028e431426084bd242214143a08887088610c42229392a7b31d1c3a984bc866b051c2238334a7af18bc0ca866a888f121c3ba8efb164a0fc431781c7088d4f5654b83a515014f1e15b87749caf32cc5724335828e3d4c2ae833524224f1c72b92c527aa1ce444353d59ea60cd49e3855d1cae4b140a384bd0e8a221c9084d2b95f62c246958b0ea58b1d2c3ab84bc9caf395c7a983352422051c96284b71a4e1d8a962cf53028e0cd49088e570eba349e15b8d269caf3d4c19a9211028e4f5c36c92c50656395a9a4caa115160cdc9a452c59ea60cd432b814727ae1ccc9e39211113e4f54048936525894f5e7a993c7028e157425e873d27ae10ac41a53d79ea6157425e873d0a0a4f1c19a92110cae051c44f92c527ab20d421f82b70eea14cc04253c79ea60cd40a3855d088610c422293c7096e4f5439c874b0b6613849c953d5866a4f1c25b93d5105e1d8a9eacf53066a051c6889210a7a72a2454f828314ad4f1e7a9814708621114221855d218a12f42829393810a22f634787df117942fe3ef80849a230adc1c5c7c90ee10cd67a98147189e314436c87370ea21d241c58334910f3bec15b87710eea14cc3f143358aba3bec732833510690e661f8862e872f070c0084335887e10ac19a8399072e19ac0b5819b0c5e0fe40618533057e2714228d10d18e50e2e7a98c4f18a21d243a886d9028e1574246844308620cd4443838b072f395c5a9438b888a10c422186310cd605ac3178533269e005c4ea85b51a21051e7a9855d07161b6477d93c7217e11441cb87350e9e1d3481f80590bc220b422a81c303720dbc0a391b99e1e3eae5468a5f14ee2ab47d58a44a17f00849a58985038e006a1cbcf53278e42fc1cb81c713fa163434c50bf9ea64f1c85f838a9ccb187c3b7858d0fc511462ed91b8872f4f1c1c586d91ea615743188413217e12dc2f0865724220e5c1b793d927aa34a49d343979df6104c9e993d70e721d2c2d993931cca11441df832709c20e641cb829d0082005c06188bd02a20b8c3d882a927b24f6c6528ab4a7b70ce41f753d997ca2a2a9ebc4131e1e4f565f28ab4a7a70e341b650bf8db215742468c510e6e1d443a488350c624e8499893bb114242fa9e3cf53278e221e30f88870edd4f465588d29150d4f1e7a9934b1df618c49e3865727a24ec421d90f90a6636ec8808d2918e54f467a9934b278e17841c593cd8db20dba9e3c38b0db23d4c2ae93c71df6157431893cd08764ca433581950c5e14cc00c93cf802e40cc8808c731f3227529e6c48d279732cc55c53c987522d8a9e3c87b277642fe85f866aa697007c29a934aa78b225c62453c39e1e2ad29e0c5b515c54e560449394a77f2a9c572807714f94ef61b78369077a03ca9ddc19b06dd) (ReplayFast.packedGroup 6 0x1ef47828108a773227ca049385a5ca1dc2745cb031d162b5a939c39101821d249bd93850ede1dd43e586b724d5030609983910db2030493987370e72232ca2d84b927724fc437b86990ee22114314945f00e6506c9c953f187221b6409980c124e61ce446581470e6e516c25c93b9113a1bdc046940d27e14ee692d93b8852f432414b846aa8bb03ac2f3541b85620c741714f2b867e0ea479553f19d0611ac0dd8628a4e704cc41a80c182660e440a3945d10661d8ca2480c1077e12e444e90c908ce0c8419380731cb6075c88f92729d73010c02280688183517409983910db2051c3b19449097251fc2ef80c11d72450c34c4eb9811e02340dd81c503821f8c061819d27e1030631486270a66506c30683c5018249cc03693928183094c1ce80c100863ae4422547f8bce4ff4299947b0c5219b4563947d90d63ede7db8ac0a8f7506c9ac547987760da2a2ec13307221b6424684b70ea2517499893bf2686191c9d0545ba6f61adca2d5449a6f612ec9c2876f0eea0c14037801d2892023c3f154778dd221aaa3ac3150fe951ce3b794719d36189aa37c3ed28db0fa4a35c1ab02b904ce4318132a8d32a946b78aaca8cf29ec6b78a82a8c32d8452851978fea0b3c3f8501b87da406c1f5428582ca01ca099c1330d220e44417808d0db2465c314855102ca05bca068073010e1db40ff82852669511e5838b011ade2b52745c4cd0de9333e8cd8a7c8a17005c0b48299a84201ca099c3910a1612dc25c86d9028e2cdca30882f1a421d8c6678299002e1f84a10944706421dc403985e71d1605a409942998e12051c1c886d90a1612dca3088311a4220bc3b18ccf166e123408c82990c522204422943b804625d46b7896c85334d640ba85e703220a643064ccf966e228ca1d80170fc25084a238771111202942f389790c4a04ce3068ccf0266030aa1dd43b01092eb65d6898a9eaf2a442d08f56a8c3142c59b936507221b643e488450ee25184314887910364b941958325058151863e48771108a517ca308eba85330f4c0a2829908c94e465488c6915313d5e5488f5715314c4e00c8c732626275268ccadd18d22b22285c3910db2051c246882f166e516c283850b0ea212d44188d21272221e44408625108a1dc49ca801728420be4039945d28c634ec8d380c31d52076c912839f1a31519665e8ae29a3319b407b8cbd15ba2a4c68c8a64a8c7038c1b75391966e516c25a8629272221dc422877128be01cca30d4212725517e036816901120b02a2ecac523362ae29c8cb37028e22243f0801700324e446394d219a42189aa2dd37b270a0c1400c53958d1e4e544e4545988ce11ac1e98deea8af4afc10a54558baa06342e85453867e2a72a28c10514294dce5728aa12242296273cd37315190e4673c8390a89f02f4021544d905e1a62a25c3e106d551260ba926b0b1a18aaa23c3050a5a21143b882b128010c163b783050ee9505e41989cca76b0e941d88a42a3572aac282cb33152d0e461c88147091a1c248d59417276a1414a23808f011a07140dd87e32896513444e877105ae11aca24544d811a0b043b8544b891a3e943b880a5106a01a4a24d3ff1a55511e1c891ab282e4ed42828e9b1c861a62a22d4270f662a6ca1ece9d155d509e5568e9d153141ee00b94269a572bec83d8d2aa84f025400c919f25854eb61589445011149ce00c9272a7531dcc04882c08a0b46aca0b8391091a1c249d683912356505c3ad8507276a13e428288bd275212cc3489427287a18c4908861f2886509463954438fc23b4aa1ec3912356505c3ad850709f2141445e93b50d224ea4259848d0bce50f4a218072a88b09340ff5443891a5084a1a543f952e50fc540544195362a14a1fc3a506b950d600b9434a87b0394a1a943b8fc250e64228088a84f1234a1c85e1284e4842a1cc5e701ce03bc03994350fc250de7d28088a86b31cc04a801912ce50ce01194318ef6486a9d4cc4f0982316c037807127514ed61c891ab282e4ed43ad8c750966141c9f986310bc24844a139425285f2c1c580942d9a122c3aa15c21903fd50a68d4814b07a6077aa0dc08d0fc650329f9c6270a66179c9c793f3283302343f153b5872246aca0b875b18ea12cc28284f90a161234384941b0c62178490893ad106250849da819f28321ec4a13942515f226dc51b8b01153e2a2435686cf25e608041058235048a1bbc50a80a7010e0ad40ff5427844a0dbaa0cc19f275a0b0c3b88fa5281a0b6416b8263010e030c1b7829d014e03dc0858d3b073e5064015942515662be44fd8a37160e2c0454f8a8914ae486c876820b18fe1df450a8c77220e36caa12d4231cf6342c5555423955e34a454254218fc20ac43b8541f82de021a9d6caf716162bfc9d68b04a83350649cf8af90d5a2c02a0cd419155639ec57a54198d9e1b4c3569418a83b1dec8ba541b8c52189c8d5941707221d6c2838c750966179c9c793f30cce02fc3b68087043207fc142c28505c550663bd8afca82f1d144659417205212f49f1876f222601bc3ee81c1272546ae1c8848d0eba505ca0c85e1242220bc3ae870928361bdc8d5541987221d943ae8507282e12cc2468709283220bca0d85e701ce03bc37b8e971f4a01caa0dd3431e1e2aac9b68cdd0da550661c887650eba141ca0b84b30bce1bdc9f954179196)) (q (ReplayFast.packedGroup 6 0x321e5498c871495528e190846505120c32a50ca7d04222992a45c1011321513654783a914c14c3e2bf858d103538ae35b91771a4f0c1400d4cd586424f6a43ec0c1028e21f4665929a90fb21f44148cd5028e030470a887d261e348c415947a90fb349c7158cd5028e0304a26948b091a45dca508d23292e1dbc43e8865293d52860a380c1261e5132a45d1f30c4a34b2a1dd19d1399335606081471c2a33529cad49b25f633b49614cd5a89a03040a38cd50f924c3c3b74e2ba89a349c0608147091a1c2436c9177272a1d2c3a88e2b290a5204a1d53958db2513469380c1028e4e543a4948b1c570afc71581fea91745dc66a866d0f921a44a40876f108a25b44ac89750c4a13345fb89cd1f9620846345395918e45dca268d270182051c2468763096e4e54a42d30f292d4e5634894811c2a4e52a40c69102e62d449bf544d81824a6c9efc2b7028e0fca9edc24d06194f363eb889327b54ea60218045073e0e941ce89cc9a4f03040a38e15018220bc0a38d2719ab19b466a930f8c4a0fd266acd2319a9349e0608d272535491e13f830c9c3f4f7c5384da19b422b7a25fc2b300e50cd60608147097e0cd42f092111c3e0dba19ac335107e12fc2f380e701820cd4a42814729024f8c41492471d2d0cd606084bf091a0cd428385df279a40a49f18d23261e1adc465944ca61f1c243b091f312ce25b435686cf04024bb44e84cd5938633544354e9f8202377219ac4bf0bce03bc0a380c110c63a7c19a80e727524f8c81486b723e6022ca26433581de1b6425c87330e7220cc417836900e60f6c44e83f307ea0b5c19a4e9f897e179c07380ef0182218c0a38e9f189e01c42a88627248e526c74b5247818212fc0a385e701de4c3c6274e9f891a3a7c3ad84b3293e491c039548181de4ea62598c4e9d3f12e4627cccb00e512fe0608147097e313c74f8c50a6270dbc0a08368897f03040a393a9291612fc98987530e82348c4149498a6274c4c060814727525202989d48b098214e40608863097e051c9d48d23091a1c24a50875723e627544ac896d0112259c01b893f1392022c04386ad0c8e4c4c36785b90b7626a42ec818b10a95286a4580c110c6051c9d48d23091a47cca4fc9c50112022c0439434a93b3b2c5a6548b8182051c9d494810db203040a393a91a46522c3a484bb00de527469191f313a15276878923aa9371f2497d548b8182051c9d48d23291652668f9808b292f1dbc18287e2a91703040a393a91a46218c74f84bb0aae123427088bd060a47cc4ea80870b6a4c4a74fc6d9096a3a7a9d4c55118b61b6474fc3f307ea0dbc15b86668183030441580c11f564d949d4875327b240a403780710aba189c31686b71d3e1a6400e80910f96525a74cc0911d314fce19f948aa7533eac9b293f3205212f403780710aba189c31686b71d363a7c34c801d2751525e1608772a92b4ff42f3547b8112022c043907aa7e703043ac936526820304a3d93f30bc2524e420836aa7e751ec25985070bce03bc03980e71f564d949f98e971d363e92a3dc0c11f5612fc3a08753189e4d9462d9472a7433a6c3b74fab81821d343a787350e8e1b649b2870927423eac2f0947b291320b4a445491956652365808b071ee22a7aa44d3c31e1e2a9452f8aad155e2a34266823f0f661bd2a3dc84106d93eae9d084b901821d343a787350e8e4d94a448fab105a5234416947b0bcd523e52d8ce114e951ee8bb947b0c52016434c81bb038a46e41eb814c9f5752249d084b901821d343a787350e8e4d944168fab291b180c8dc4faba2ee179ca3d8629105a01644208a790d3206ec0e2814d1f5601dc563548b874e2d9aa44c0c1290b1b64a24c84106d14e86060874d0e6a1d1c9b28c5128914d9641480c09a5f34bc53b5353a6a62a129a3cccf15b936863238b06999f191c580439186de0da41e880f281830e4436c80c1199e195c62887370ea21d246d086570c6212349d086570c62123442f88a126624d949a34da187220304667848d1b41519e3db8db29b434ca432b9484999f519c1c88ccf0e66030439b8c510bc21ce431886d906de3c3c9e18aa51b422abaa33c82f199f333c06083910db2123438494670e921d2c62885e10c62484416190df06de3c3c9e1899313ae2a945598aad10aa32945f286790f7e3f7c8e7546996662a729b2c36f018a17645728add15be3dc45494ccf828e03041c88ccf2422178431886d928ce51a43e49364a90f07641ef53659126436c444857f26c951a6a438ac4a8cf03041c88ccf096e178436c848d0e121d8c318948925de511ca11885528ce1004a3454898c62511ca43c36f275d333e2ae86d9091a19ac3189347290e34a49dd8ccea90f32cc57154858c624f2aa41c0870109520637b876ea8ff113c55140c190c60302a2dca0d0de5501603e801107394fc6557807715094ee65598647154d48de0e29236a4e719e45865237837a18aa75dc5b515c904cea22886a81833aec1c8813301821ccc41a4f0583fe021a75dc39124e645dc09980c10e961b64782936527724cc491b8771108a3aec34c8628a773501444f9384a46f1f3491b9101203228d651a90329d77517c75d82b127253c161b9839122ee04cc06087330e961d2436c8709033e4d949dc93311e1e264c4eb8a13154a297c5568ab50cf2133443591290f7e) (q (ReplayFast.packedGroup 6 0x4d7c3188659113a533ca689349082653248db82f90661534642889b713f62c045388a89153e2c1c57187b3047e28643f884e90de9533e4288ac483e705ac3bc81f3161634cc561929b0c5a1dac29983f7228e10b4a5e41f382d61de438494d103e64d7e31682978ed60fe20f9c76302f61c2431881990cb20a0444e8297082610bc21694cf147626ec4ff8b03161e2b5c5458aa126d62c24961885916ae4d7c19b838119be159420381b1048a090c0f954d1958e1de4a68947d0cda4a6aa68c631158e533e4288b0115aa2c1ca66c7b31909532e3c7896ca993119c23581db07bd531690886288c4352cc56a4441888a110422180170c4152ce3238ac8a6ff4dfc5b550178fae0c9418646218826110c22291cd012a405c80c8621206552162668ad492db03044b686e327023124662939ba73650ee5a988c6a737221c96288c6998b1d2c3fe8cc4a707022c043808912e25014a1d538190c608ac5a9496d81824e0c9cd938112da531c4e194b32286521477d81c725854e069c09143290a3bec0e394bca73747cc15f94c50a5a14cc3b8822100e61f8c0b58efb1a594e06a6394b3138925b69c180c112da1b8c114822b04463f9ca63939b0cda450ca4b861f0c4a479c1cd83f526fe104c9c0539ba98e52cca64929b2932022c0438089242214b4886866a92db4e0c4b69143292e14d4a4284131df6071c00c939aa90b450ca4254c9a98e52cca4c89c90a5a14cc15f94c903fd25b606093830dc6531ca59949912da14b429982bf299308843b8929b00e61f8c77d91b6a96705cc5088b6b0c5e221c77d852d0a6601cca59801692db0304a63808b011252644b680230fc614b43d9877110da0adc4f48413253601cc149819921922742a63c53509161dbc2c59496a98b47cc15f81ff0a661dc418487e2a98748442f554bf8c52189c0b5852900e5501e4b88eb928754e562a9866a96632cc4045538381821c243a5874927f6459c9c192c316062b5c0b893950cda071c69684cd213231a43d88ebb0ee227f415b86e327b208b29cad3fb22ce4b0c0b893950dc608ac11186290c5e14b429a807307ea52cc4e15395a7f6459c9618171272a104c21f9348a72b1b8c4f483f6a707501c3a580c1297e1b8c1158223073619b48b393fb0036005c9c1841317de4e52a60c3c925c152fe60187710f622f4aa03d16727f61d2c0609407297a05c4a5f86e30456088c314862f242214b429a83f50cd62714a59c1c3296552fe9fd9167297a1b8c0b889e907f152f600b9016a80f0304a0386e30456088ca5e8171106a10fc1fa54bda2ce4fec639929b221a19e49ca54b38336030aa58c5b51a95501e3a580c10dc627a43b887b110da104ca0351678f9a459aa03c9e907e54fee29987cb0edd4b4621592d0a04b18c490888550d4a0b0c81253df880e2152792c86f10d60bd4318921110aa1a941618f24a7b3178c2f580ed0c194f2e6d9890d062d08e619d823903ed34060388d00a61b436c039503f97c22812508c17307e921f64b889cd12da27144ac862187524c3219ac01b02e218ba060c147207e030437b8b24828f0cd443e8a110c6212340a3885f111e4f2a0a3c335028e316c43e855d09821884508862f0cba007c9ec8175011e525c19a814718b64fec50853d9866a051c62d887d14224f1c5a94a11866a051c3108c74828f0cd443e8631091a28440a3932927953eae7518ac6942340fc7d58487066a188443e855d27ad051e81f8fab090e1884317801f10fa06540ba808f292e40fc7d584870c4218bc00f887d032a05d40da83350db218c40a3848d14222c943ff846b27954d962d08ac8a07f21f42ae814727be2fbc0394d2794ca08fc5494335866a20a4310887d207e196469380c1003e121c3178175011e525a693c87d028e349a81fc3350e8e1d4c81486210c5e21f42ae93d9028e2c9418287b10f961ffc00d81b5280d395e3568c32866b21f40a39365207e0cd472b94098f922c9219ac87d028e0cd49b2903f8eb612a481f53a1849a50aa962ccf3278d0cd619a8e5728122c9272bc87d028e40fa19ac87d26ca48443108147066a121c254862f0ec20cac74a9458866b4d9443e92110aba051c0608335258a0adc70a82311cad4d9643e8147096240fe0608d279a4e33cc3ba4e5786560b8a693c2b724211d065528aa7199a2ab2310c7410d221a3c43e861f0aba188472b8d270981395e43e855d1cae1d0431086910d1e187c36c8d27207d18863a0887d24221a4434781470c42187c1fa93652886006a3a0d4b31cae21f42ae93a11d3252c426187411cc952c643e92112962395c0a38b25168a450c3d882d70d3206eca03d4b5280d52ee55e94b990a252de3bd8ac0a96b11ac4238464a74352cc72b887d0c3e1cd49d054b39cae20a443e8e570aba4f6430f8147164a450c74a87b10ffe1a640dd846b280d40960d291ce9caf52c443e861f164a450c18287b100361a44812866d0c6212344358e56a7f73a5442f5025a96221f430f83052286006c3488b25204a1bdca4b5025a96221f430f83052286006c3488657168a484416c82d7056e12a425885e1037619b431881471d2a4fec23593b1231a4092a58c87d028e18841fa80c0a95f2acc54f8ae3295b0cfc8ca54ab8c8e2a4aa54c3f305f2119aa53c32d077e1192a52c3a9152521f643e84871c55) (ReplayFast.packedGroup 6 0x33ac0a354f385b21a82a78ccbd232a16d40d780b30bee0dec03f8a15124e0d1421154efa53a191c6c79043245e2152a75c65122fa2152a48c49f0f0a1b2a9fbcc4b157d25b62f5860120b908e63238e5f16ae2314460890b115a0ab411c427f875e49f20f9c27f03e64c9c3cb896d0dc60e4c9e18e8b844e3a2a7dec0e70bd509fe99381f30f2e1b8c13f8d93844e50ea13fd32703e61e5c371827f1b260e4c431863116a6195c16193f1277e3c3c4c98a77265e174c63286790b9a035c5184e8b96a6218a701caaf16662a6a6c9c1f30f2e25b213fc1f3264e1e8413f86e3072708aca1d427f83e64c9c3d086e3198a31220f9cd93292234d413f94910ea2364c58781f3156a0e4c5848b0313fe26ec51d93270e122a2c19c8ff122ea34a43bc87810c62497c70187b10f6e1ed43b882a927ee36240d581831699380e56b8b03099a3a2c84c8e03046a19b407b839d08263ef461154919b2609fc0f98393278652441dc8ac6a9234c9ca0394c70dc608ac111910f2922270a6c9c27f161e07cc55a9327158e364c7368b0d15164dac93e4d9383e609fc55a8aa1067e0e4c5868b0f16122c0c4ff89bb147629cc1d48b63082e10546c987b529a736cc84a52938ca2193c63b4d93960608fc1d48ab5067e1c241c28b63082a105c4dd8a3b1c36514437a427f9b26534c69a827f29a62bfc9938393161607cc5588b050f662a1c51989f7136621b47e7904522ea1de43c187810dc62d2c10e822702f64a4c88754df8a6a531c91c94db8c5e065488c54d39b2607cc13f8ab100ee2a1ca6983b91585534e13f839303e62ac403b8a87264e501ca6386e30456088c88789c5292314b403980e306d551a607d8a149b2709fc57f8393160a1ecc0f9946915612c863008b209a6b0eec5de427f84fe34d40f983931b25523608680429b27364c5809445960e4e0e3d9932110d5364e9938d930f624e0ca6386e30ee21dbc1158223014614b40398679011251f407191f8a7071b5c9988fb69b274c9c384886d10d6104c98e8d930ef2531c371822b0446443c296853329be01ca6c9c8510d361fc269ac27f03e60e4c99387091b261d449c18d34a80f1b5c1b45383a91a4e0ca22857910d2501c54d87b31531501e3d8833f208e501c3bc91190f3621440bd94c329221ecc3dd8a6b15ba0ea4327916f1409524653693c915f9501e19f94c70dc61dc43b7822b04460aa4051852d07de0224039815101c6030c1b580f7073e3c6a9c1cb3310da21ac52e89d3131e283c54d8a9908364194842938310a621443f8856b080a1514793538395322a6c507898f13a61de43c094c70dc608ac111910f139a14b4053807302f6230487a88ad24071acc3774d35955a2abc52f8a8d26921ecc50c88231a69364e13f81f307264c9c384876329d652441148fa10dc61e643bc88510c62480ca228d931f6d480e435844f1b2719b4a6992ee84ff07cc1c9827f0ea23c3c3a893f11a122ab269acaad14be2a343d9823f10d60e142fa86f484ff07cc1c98763280e480c1b982650e1234d413f8d929f1b45d453c4d9393f628dc5808ad5160e1ecc7e794da9a6b21b46c983391f8909fe99381f307261d8ca03920306e61c242098d3510d651f47e283bf067210048ba8d2924fa1de431883b1298e1b8c100821d04fe0d849c1839d018a043407b85eb197a292a69ac41304ca19b44348d3529de10048ba8d2924fa1de4318839f0dc6189c3148201043a089c2968f8d270553be50589cf150653bc53d54ed832a18ba93ed17524fa2e5a901c2650e122a945578aad0f66284c4eb837310da21ac0d984cd18661a2c37a86b505e2480a69ad2391a6a531aa03c3930ec607cc993940729d953be34594daa80f34ec6c9841327ca3a8c20c8a9b153229d43d9840122ea34a443587790c6219b4a6386e30c4e18a4100821d044e14b4a038f8d82d201ca6c9c86d1f8a364c7c654ed83e60e4c38494eb954a2ab45578a8d0f6621b46aac4cd1aaa380aa74c6670bd5539ea6292111ce5539653d83a51521383e53e83a515250e4e0f993270e921e3c1c98b0315ae383c371822b0446443c296853500e6270ca61816901c62b9406180f72961538e0258a589c1f2c3c55a874b0f1e4c9c545833908021b8c5868a7315160ebc707499d874e0e121c9d327133a1e3c37181f3072620d2a70d2e112dd0e4e115878f0446443c29680730a6a538443687b10ee2028ca2f808901c60e4aa70c4130f1e443c296807327f614d4a6fd4dd01c605a41c9c0c307260daaa6ec08713a202241dc9404a98703bca61499d83e61d2c4ce937ca19f0634867499d83e61e3c3a4874b264e1c244ce4129836204a24cecf0f1339536e266886d18661bd420d841d0d6a480a6c4c40106720fa24cec9d714262a945568a5f29b60dcc6c48fcf099a380c436886b0dea06c44ce54db9f9e133453b83af1426275c4c98d3b151a2d8c8b78fcb083e53666a894d78d6a445aa6ac3af0766290283ac23d20e936263d88d8896e32dc41af4129834e04a2a69c6670c51532e29c8072a693297c1d48a8ca64f1b540a341f392da1de436b94cb223205ac9a481f313024d7c0b586310cb20fd42098ac710a24c9ca68cb0726421ecc439534982d64eec9af41f392da44640b5879b29961de435c81f30ea24d245858d3326bd4d260b587790e12)))) (q (q (ReplayFast.packedGroup 6 0x2b545718f49151212746308213041654e42a6878b12ae25747b395648c431ab43ab87e50e122edc7659501181a3b8c31095111e961ab424e8c6118da0b4cab894ee8c4318845645571a4ca082c63b8f67104e0d4e1a985d49ecb19e40f98fd70eae1f94aa4957113f628dc5808af915aa2b8c7a48ab30d5a303463082d310de411448f8f650f1555c6aa4867903e63f5c3ab95752ae228ac4f789ab159e2b745568d0710d621bc17a841d199e473c42a557586921d5c4d38a2713d62b3456d8f6529dd55c6aa483490cf21c243568c0d1e962edca80886f1dc655c455395739a0e546aab8cf4b29dd55267eb94f10cf221ac43787b108265524a86551185022ae2310c6212a2155be3bc9174aadb192c3c28850968712745a154f18f2a53c2ab5c85122ea4ee2ab4c339041654e44138f670a9a255c3c554e9a4225314313852d29d1559e87d8c76aabb4fecaae8018aacb5154462556383364eec149836aa57b008495e556184364c42aafc9d1010a55763e68844996314d42458cb11d6532ee91c832900da556c65d549d932629dc4eb8a13293a2ab265dc0871975556e10c82b505c5556611a928f157d54e64db89fb16022b545718a890d5a127463085d1041616ec2dc88ad1ece31ec4ad88b70bb21e2c06a9538aaaf25546948970aaab14d44f65553810e022c0208045053a55461e380849e932c0456a8f4915c5553e29691f2a93b397ca4e554d8c8e27526d1ca111b46005aaa5c53527f6459c19a554980de4beaaa3d16500e555160b5862eaa8755042968774aa833b34039553fa2ce0062a9cc04d0a8e13caa84c2e32452080410c8c6112e953c619482b7044a0b8a7ebd4f10f223f5ca848ab1161607cca7887790ec21e545948f0f253a4e3457055099fae53c43ca8b292a724844a84553996161de4a96d29d15c14b9e5a9832b25cd53c6a788c4b2a7154a66258ac2a9e33f5ca96937d03e61d847eb94f124e654a2964ce1525922712a9ed50b10dd54e67eb8ac2aa5b3f5c0f980c10ec253c4a928b212a5a2ac49399538995b01845a58949195954ee3de84d30ddd32b659385a3195954e6561886f1d3a104c54e83b91d8e43241b581dd036e4cec046953784ba0e72a96d5252a1a54b45615533a1d21282a78cfd7161607cc57b8aff14de1c245708ac329e22ac4a998c0d12c21ab4a489535946627dc4d9951b10dd54ce7eb8aff03e62bdc5378b0b15c21ab4561896129e22ac43849491146627dc4d9867d0cfe54145939091169553c6a96950d07ea0fcc29694f102e20af49fd801aaa5b4fec216842f297953c68f9817313893f5e0f9876129e23f5ca9687790f221e545948af924224e3454091752a122aaaa96d4f12a5607cc7eb94f10ec254b47878aab0cf254a2a98d211253554b67eb81f329e22be40608af313d6289c4d387612a4a54b433c8d8f181a21bc209950d1556410c74e86310c962a5c2f5951b26624cec161822eaa5f0ad49aa552d83e62af47ebd4f11fae54ae32b905e9faf07cc3b094f11fae1e545949211271a3c3ca959509155954ae0f98761271a3c3c90887790d5a542453b914914bd54260b5935ea71b4844a6180ef27193f5e33c81f30ec253c4a928fd72a123c3ca948aacaa132c044d589ef14560304590886b0f62363c43784132a1a2ab4a138abf20860ee431890c91d8e3af499c4fd78e1207cc3f2876129e2549433c80c11fae29c4a848f0f14be54a643784132a51542650389cb130e139c6c78f4b1d963034a7b82c3298601ca7ebc70903e61f943b094f12a4a19e4a8487e509ce3f5c43784132a524d0ca8286ad2a022edca955529aa4a5432a84c7092a52139c3568709176e5404a828c0d10de104ca86952d146e2acc9f2904507724cc448f90c91d8e08040e58073172240b4a84552d9dc654ae4b08f4b181a363ca7b552994c21ab45db9501181a21bc2098ac52a1a3d2c4b08a172a362a8aa93cccb242154963c9852d0b5612cc32a8562aa430de441353398c5248e47de85eb281a4ce2a85c4132a1953c60f987610cf253c457993f716022b744d589ef1456139c3f28ccf1b1e4a74435886f1dde1e143c382f529ed53c633c81f30ec253c4a8594fea14318c42e886a30a8654848505523802e4062a85c7092a1554863de951f8ad21bba850c63116a6174c35286a305864282a85d50b09ce3b8c356886b0f7e540460686ad0f221f9471b95118d4a1a8c8568db3128a168c24f85470d95543e29685ab0ac553c633c81f32a1e2b6c4f58a27134e21ac606886f0f7e16d4a7886e90bed543e33c951114ca1ab450389cb130e543aa88c6791dc619e40f9876109ce1f94384951113c62b8c4cf8f4b1b1e2584a828c0d29ed54766068f2710dd546e8488f26aa3336cc3549517928a168aa8ac0bf06dd544638486792a21544e793908f8ca2423aa88c6ad176e5404a87c86b0f7e1ef4a87530d96524c32a87d4f110dd54361fa83f302d6540aa85cc4b15715426161878a9efb3df443682e905e209c25acc2050d9217642e8818b16b1541e0c386aaaa0b08f43df928ea3f715343654c4f885647ec6275503856e01ca7a5c7851e96486aa80c03f007a1bca7ebca0b075e3f5aa7fcc4b157953f65a9929aa9f714b42b154f98a962142932c40924c953de0308b4b12922c9c2d194f5a15a1aa2675c709091a) (ReplayFast.packedGroup 6 0x33ac3528cbb15160ebc11c4cbb873632ec0b58173165232c4aae89c299770d24336898107ea2a8420983a9047e0e1c0d191d898bf2264432846f03b61e9a3ffc7ff1687312c9aa47ff83e6188457d8b030d5a2c3c5a18ab518be4cac67587ff151645d469487790c6253a485a8cba8fff07cc3108afb16061ab49958ceb18be2d0c9aa87ff2a130f1ca0a9210a657188462f8b43156a4d540f98afb16061ab478792dd19d61ffe2f580ef16521ffa906c60124194b760f986211e1e29cc3b08b0f15f62c0c3568b0d0e1218c432c9211065633ac4288b210ef2296465883b313f254bc4e149f994e62bec4fc83b915420cfc51c4c5f8c422d0c55a8b0f26aa07cc57d8b030d5a2c3457286471a52215462f8a8a9a8b34a45454c5f96b21d5c1e38c5e96b32b94384909115f62c0c3569491137628ec2018c7710a227fc5398b592656125c60e834519e316d48ad4c1d9ece4b745a34b438c4254243108b4315ca48443ca82b72a9635125a1c6310c42307454583e3161e4d540f98afb16061ab4586870919d608e49b5842b130238540ca817319624ea211ccafb0e121ab4a488a8b13fe26ec51d90fb16862b5c3ab8a7319e2084424b89b10471307631081f315f63074a84933996061ab43848659242233ac9af8b29056e351699c83f8983b1884a84862115ca2c3c6808c1c98bf2b5c6a28c60983b18840f98afb0e122c0c3569491069254743ab8ad718be1e1c60e9192aa3b07cc310870916062bec53989610c621ab4a488349183a2152a8dc22f03f6550a60ec3e3137628ec785817b1652552c0bd80730aa6553c60e5513892e17244138347068a2d1a9aac621158d4ce631181732822270a60ecc1d13851ffe313852d0c5248e406093390ffe1db42f58fbd0cce4d544e1550996d648e44e194ff857e38541fc81bf02d65276594955ca7ef557496189c3057a48a29a6c30307e9444615783f2986b195c61a50df8b6a2a4a7ebcb290f9a3b4a7bbcf77104d3c3600e80f2923f0f1c112829c8c43544c33c8621123e417c5a9861f10d61ec44f6491f8cf218847eb81f329fe4fdc38487572a564d3443587b110de104c78692390f2218a4313852d0a66503448f8aa71d3a437a48fc5ad10de104c43587b1181a3b8c3569501109a1f94a4e8e9d208a235c48f950922215276880832326ba2a8a786c6ad1e194d363c8863116a65274351886b0b221ec49a68abea93b1ab4a808f0d1dc62d4c1618631109a1f944378c0d18962adc55190451572235c48f949caa2754a43105509976e1ab46308c6d05a63deca4e50df9572437c549549d8d5a54045db849d18c231b42e885d90f1616ec776805d0b364a6410584f302460362888cab71522437e1df8c40a04b152c3c54f0d8f22552ca7e8329056e556ca84922913a936be3c386cd05a2214a310c67903e63f5c3ab87091b5e2bfc57b8ad31616188455886ad181a28cc4fb89b31e193d963568c0d1e1b21bc64995728c4336bc310867910d621bc3d8841314223c32792c60d0bc53c3670a92c9138a1e545948535242244426d7c6210cf207cc7eb87570c1e36bc4d38a2713d62bcc5668af91b1e21bc6068f411e4a3c3455590451e4e239420188530ef20b2406093d918d2377454088250162413a786c1f31b5e2be433c8fd70eae2b34310886f082627ac51389a71e4a3d94a898abc9b5f437c6d786210cf23f5c3ab870910d621bc17a8ee3204a52744f789ab16022ab46eb90911a0e3d0450290070aee3c345f981210bf95276771886f08261c243568ceb27b25274a938ac4a93b30343569501176e21bc7a5957314ee43ec6ee81af29394096771886b10de0bd4812886b10de0bd420986ad176e5404a8d951d2a4f4f942668ddd17fa03dc11a8068a04b27bc4d59025160154767719024aa372b147718f24a1bf188433c870921be2c043568ceb26be21bc2098e15142227229afc535196205ac32c862ca1bf55246d786210cf207cc7eb87570e1221bc20995271eca544c55f886b10de104c7718e1505ea1ab45db9501181a437c87d935eaa271d5c19685e30c1a0f4c232813b0bd54d7e8458db3035e377286fc413142254047718971204a14d48888cb0812f027404b84cd09e13d960a3902922222ca26d7c6791fae1d5c56a8daf0eae2a945678a1b13be266c6838c0d10de4244a8d864b208536be7eb875715aa2b3c31086790fca36bc53d8f4b21f6397c4cd8a1b13be303443587bf29ed3d26215950c9b5f1d5ca7892111b5e1e4c06093d89b5f4844a86954100e60fc4a61935f028d188633c81f31fae188457f8af716162b846d78ae10d5a2ac43848c0d2922341ca9a4daf8e121d5c56986ad093a1b2c3bc886b10de1ec42098a112591188633c81f31fae1d5c13287e50e123d946d786212a7236bc35690df136e27ec56a8ae31e922acc5448c6105a655a286fd51d181a437c4f18a1f133e2a9c53e833908023d2c6948d0710de41147938905031a060c1b0820b2035437e3568c0d093a31840158f4b18da437ca80886f0f0e55c4a898a76aa3b266c4ef8a1b154a2b2453d8f4b1a0e4994a8e4daf945626ac5678af315ba2c0454190fb24ca21ac43782f52aca31dc49c87c10aee15b46d755659926208493146218eae1884a9ccacd29df333456d46218eae09943f287090d5a18844db89fb146e)) (q (ReplayFast.packedGroup 6 0x4c59d4ba58d5a2e4450e86ca92e32ac41ffc5b51df9004e65287ff07fe08e44b8870903e61d6c2739513002642845418a5115fa1de48408c6715ba2ce40bd89ef14561eec7e088210d5e47b49268ba49f832a0c3849081135627bc59e8ceb0d96084c2f5867920ba18a488f8699033e418c7e68a0498cf1e7c59c83b115fa26ac4f78a2b01aa25fcaa48aad02d6218494d88a10cda260454c83371e3a457c8c08ce705a23f021ffc70903e608e43ae875b09ce1ffca8989710ef2099459c817b2a9e0ffc3d986ad176e2e4490d90b90fe641e4a8089dd17f2082c10982e700c22314239893312061284633824687ff08e40f9875d04ca1ffca89801312e21de459c817b2a9e1ab438490a1145e26bc4f986cd041633ac90d83ff0bd6417498e8629223e18b4874953b0d321dac8a38aaf1dfa2f942e08fda87ff1de452986cd04260ec44f989af145e2ce40bd884d15be0ffc24f8a1d07c62314875891d0821553e3568709150a3f14505898b0d9a1fcc7ca8bf90596079ca2b50a18f3e2d4a4b8c0132a261ffc0f982390eb6139c3ae826512e22a0c8508862aa930ec419c8dd7216e31fc8bd918119ce0b447df50a194a20ec44d589ef145618c432b8b5315ba0b0c06a8c6512fe17647768f67093e22e463b805103a204aa4b8c7ff12e2218a1ffca2f135e27cc5428a5315be2abc1d880d50672209c7bb835d0b7216ec105821307fe22b450e88c10c8a17624b8c6ad0026544c3ff81f304721d7438486310cae2d4c4b883271a124282a9cca7718ca29120abc2b7168a055a4b8c6570c62291c53c8c6f1571160664085af0b021dba0abc3272ab60adc140935705c625bc4b882010762055aa8ec82519cd42865428adf16ae4282a7bca77076229129abc2b72451428651789f3150a294c56f83b101aa31944128f770bb2080450e82e318fe0adc5574d25860207f41314c679722287408285cc8027004c59dcaff04724d5a081cce91609004e0f982390eba1d6c3ff933902062bf44f78a2b07a6046c27380130c022b7433c85b50bf22cec07b88631672076c70e80c50baa125c8bd8be510d647b40d7951c80272bf41e98053023619e459d8013028e33ac59c882103b63492009c5e315ba32f42da80f70bee053426281cb00252cee4d586310cae2d4c56e82c31675040e6848102967719e42e68caf0d4a0614518410383e608e43ae875b0ffe4ce4a898103263a21aa081ca8513e626bc51786ad09ce1c243de87bf1676180456f931d266642844e385cd10c61de459c86cd243605ec1098a1d1696040c5934b3b8f7e1ef454289f3135e28bc35683d300a6139c3848b3b10c61de459c817b03b6053c06280eb15be1b341098fc3243619fc24f94f6967727cc51784e70c62195c56f8c670296053406281cb0bb21a94355849f0cfe2ceaa9ac6010bc554be3cf8979063646c43ba95298b0e1f8aa89c7ff267207cc11c95130eb954763dd8ba4aa27544c1e38369043654741b55527891a1b4aa8ec8630f3a2ce43cf8e4101c64ff429a91449c8305ac7209540aa270f1ca0a8b52a6731ffc11c9338aa132e4455f547590c64e0e9b380e916714ce64508f889a5716bc28947ff83e608e43ad84e70eba1c249c587ff147626ec5818afb16122c3c356877b26724e0c5458b3d042646d469553f993da54c28dac853069e46d29c1cb0915f62c3c58186ad078e4a34975535f96c22a829aac85310a20b443288f0b2a2631da99ccac70fff08e40f987ff26572bd4966cd0915e5432603f9063122251d23ffc23903e64e2c3ad84e70e124cac3ff93551a121dec51589ab150619e4435886f22f6214472f90fb0f76192c63b8a05126a06bc2fc85fd0b7e13523ffc1f304721d743ff83c70e121d6c273938b26564d54684877b267228ac4f789ab259a21bc8bd88510826192cab990c9155a37bc1fa5355a7062c0285ad0b510e54ce6684877b16b22144318920ca65728bc4d789f3160e2bf498e86ad1e96363c6d7953b1d9653da976cce916014b76a0a8072a59b2c043bd867d0cfe342c34d864b0c9a1fdc3f8885305d60b3450251d98a72543285ac413046a03dc1bf8069153d3a5e12692cc9977276414e4c83874a320a658c64b10a12d6657e8af316022d0e56e8ccf1a151ffe55f823927f118860cb836a84732d0c3ff866d03e6188457d8b030d5a2c344ff89bb14761c243078b0f04721d5c56b8ceb26aa32c45728b59156a363c65d8a8b067243ec413908b11c6327c6ee894f0b8202c45a381ef209d32eea8493d896b32c3457d8b030d5a2c3c56b8cb115ca19b44ff89bb14762d645458c9f18d237744a785c1046a03dc87d908b168e090c55083bf08560e725acc6ad078e54241b48fbd1d8e086c5ac4cb18c8e127463088550bb20804062835925da2a2a5acccb1138527e640d903b0ee508e63108b0f0ffe07cc57d8b030d5a2c34384876114e608e455a93551e1e2d6496e920d14b20ecc67589f90bd603bca928b29196201cc74b832b2a5d2d6655a8ae50c8e2d6442a423983e61d84273862114e62c3c3ff866d15f62c0c3568b0d137628ec38493550472171c65d8a8b04220ebc8a487850f0e1b3c8748e01120132ee57d8b030d5a1c241cd933919d63ef434c85850b1a4d7c5c289c284730f8c3ff866d03e6188457d8b030d5a2c343848ae50c8e) (q (ReplayFast.packedGroup 6 0x55c3e48cf30eae1144449832d10362d3c4fcc9f90d1e16b24fcc7c9111243e49fd8ffe88a3055c65581570f9234442288cf30eae1ffc55b923b0cda1a3c348937f2aba4ebc3188e2b13a2005c191881b13f216b4158806f293548ee3e4888921f21dc477d852d03e714d494581f29a23114467987570ffe055c4468ab71a2221e491d537f960233345714e2b8a6a38aa91dc7c927f61dbc2968535247618a4a06850b26fd48ee29a852d0c62188c335819b033248ec07b80c303924dfeaae89d0a4774ebc58094b115c5344643d815688a333cc3ab81570f921144449832d0862206c444868f1ffe1dba228c1571956055c3e4923b08a23854444868f0d22459c6f3445188861114aae8d11110a4feca4d8451253548ee43d8e1507e60af491d868f0d22379a91dce152a9628444e84d21888611140424cf38ffe055c3b08cf32182312c690889329364af43e4932b2aba20c43b890ef0582517c44493cd064a02243368591234e030c07b94651a763b7435194ab197a0e146938adc9a431f24449932b2aba436c2d4807100da19ac69094210a6a4f3a860c1570f9210c43b7852d2a1933ce3ff8157218248ec3ff8cf302ae3b7c4188d3b158a4ec499694ab157e1ab48ca8a3914c94a2e31893b099e71ffc860815719e648ee4468b5310c933ce3ff90c102ae33cca4d816b0f9234849fd877122ce18a429a82bf065e19b4348948110f2206c639954d1e8d33ce0ab87c927f61dbc2208cf2a183055c65581571ede340486091ba9bcf006c6f351bb8f923e940388d2127f61dc4a108ac50a6a07cc91d93f4a183055c6808f6f0f923e941188071253e0ac43e4887927f62b1491c8629281a4fd27b7cd1102ad201600b887c8fff1ffc4028b290f2a1964077938d0bce1d8499c860c900b055c3ff87c90182201480b8f6f11264caca4d83c7202e08945e2837101da077280bc06d29853dbe0ab8f6f00e2526a7b7c0730f9208947d2876f06de14d49f7480581821ffc0ab87c90ec254945908f3500da2014449932b10260cac86d81dd0b521434237846b193217a41cf841308724734073901922020cfc8dd4f35a71a01ca402c1570ffe1f244024de7802e2742402c8310ee20b6492d47ff82ae1ffc3bc8803100e2ca43ca8793100a379c1e3862117892fde00b801b17ed379e40987c926562e946f38f35251608bc35087770a66006421c90169e6b0dbc0c991a7110a18a26f3c631033211bc2358c99073e104c4288f6e902710c4a86480582ae1f243ff87930f2a2ca4402880710261d5c6f390c11e6a008427088bd04360dbc1b493fd03260a243b5937e9e6b4f740718f3527f94ce60749366a183558c5944de7aa1a2214ab1929a97ef02544ea8ccd12e9204e3848157174a1ffc3c98795165220143bc876110262fdc6f380210982430402a860b26714306074836f040243029bfc6290d2222141868018a1832b14a6795092659379e11790c100aa182c9bf853527fa379a9bfc4c12673144c59b84e4a18303a41b74bf7974a18c4a6748138f261e54594816b2a822fdc350836906de03a41f047ff82ae1f243ff90c111264cacaae88130eae0cb440d951300de2cdc2d6532b887648ee34888889027055c86087ff10264cac03692bd0f9208bc3b882c128c60222409d0c101821ffc3b0950f02ae224c5d287c9261a01cc2c888130b523e949bf80730f921dc4a1082d9267248ea9bfc3c908de119c0e581d9087231cc00d80172a9a1aaa995c4312a1a14b469050c18ffe055c3e4932b26fe01bc03692bd0ee254543ab954913a2038ca2f89d10c52030c33680f7197a17f48608adcaa2b055c3e4932b26fe01b495e806f0ffe5454aa4815713a2038c418944aaa2b4dfc03681570f921dc499592bd00de1ffca8a9549aaba1a44a068628aa2b03a403682c128be0224314866d018603dc65e8ab8a6ff1ffc0ab937f2a27526c3e48fa5044a0ca49fd876f284214d499c9552a6ff055c3e480c10ffe1d84a8780731f4a4fec3b8876f28420b6429a89d12673545400b86910c5107ce442883103e618a2995c7ff02ae1f24995806f00da05aca86954116a211143b782bf26fe3cd2995c157293653c43ff80c10ec2543c03981570f923e9415b9357168a27423ffc1570ffe2e964468f888fff055c5d287612ac61ffa6f3c37110620f825d2c75702ae34043e487ff03361dc4350836e8fff3404a4d42398d2202120f9d40d07e2112a0abc01303e62bec58186ad04722c244ff89bb14761ffc3ad875d04ca1c24a898a8b02ae1de459c817b0cba2e9457291890d9a084c8408ceb0bd64174314911f0d32067c83187f10fee1ed46f3518981d6360a5d2c6ad174a0cf48c450818f6e4a3c17387f282af1ffc61880132a264ce411c81f315f62c343ff875d2102055c43150a18efa428463b4157951629641d88ae501aa25fc4ff89bb147618c45a98c650bb20b0c0ab8f67093e2ad48a3cc7f18ed4206a8981f300261ffc11c908110c542864bf835f1ece1b242ea508196122c0c5a982c30e122b94545863116ae046c57d86ad13fe26ec51d8ebb0ba2174c24b80d7174e412c4e38ba5169631dc33d8fdb168e2c9c120928ea09728c465e4fdb8f6e1fa48258b269f9b0adc9ab8b4513853f060678a1c98cf4ff42f54b3b87fa0b2c6da4013802607cc11c932a8027) (ReplayFast.packedGroup 6 0x43268ba836f27f12d7e9998da5153523de55588f7155d2d3e31882150cd6558ca118e7b155623de7d38aa685172bf473d8aac842b14b45af415385220da20a3cb4f03e61d6c3ae81571146051c5808af90d5a33ac0a988770c4e14b43149239046217ac2f1940d0cce18041708bdf20b9054e5808af90d5a33ac58386550b5e21dc14540cb95f21ab437784d109a63e549478a3713f626dc19f8e1b048a2de459690c91b6617040a988f7125602ec25080cb042a4e7a145d211064e0b0c31891a315662c044fd89b70e1220c44f68a9f0a6a1394145819f284a1de416d82e121022f7c54483a526b611940e581d90d56295c63f9062a6b70b0c51b89fb136e0f4c1448a5728564d6c05389c8a84b067c046921113da188c29a82c30c622acc51b89fb136e3e943b889c90146029c67d8a89074a4d6c52b80838216020a9adc33f020231fc1c290ed20c6090c3518a150cee4412145d211064e468c63982b10515468e21c843b18e5051e0ab81f30eba1d6c5a788a30e124d6c0a350c1864e11920a3c877028d3a3e00d80170032259c0118d0b0c6208c20a3c1471d1e48e431486b7036a05bc0b2852d010e01cc15a942b064e0a242324e8f8c6248444f685351a0a0c9c046955b0ee2021c0518cfb2849051e1188631242227b429a84e51d1e34140a34e8f8caa16bc90883270c622154a40877905b60b845ef90c10517528c18691a305163a3aa40c9ed0a6a21143b894210146005caa99464a6b7228c21c843b08ba116400d8017012a01f400c89670082008c356935b25d52d3e0f981570fbe14cc5a78e3927bb15843134b4f8a66055c3ef876e8ffb508c73d8aa283e7055c5a787fd27ba055c0f987fd169e521c3e4878f2901521e9c78156a90347a4aa58771297a0afc9c253cf91262b0a5fbc7d7087222225a7c1f302ae1ff45a7866d0d1e1a44a4087490f1e4f3ca9f8bf6a903055c3a4874b264e300aa31cb7b0bd603ac3064b4f83e61ff45a7815710621d243a587090f921e3c8f4954b0ee24fec15f9385002e02548e6893f006e25d44ac892913aa133411f83a90b6a464463481b11f961bd441186b5222e301c2bc8d50a70b11145088086969f055c3e4878f0bc91ff60ab946303e61d24348868f0ffa27e63e4878f169e27e43b88845270a436c9e682c098071f243c7877113fa4f64601546382ae518c3fe8d4ea72706d40c89392a72b11ac23383c91bde18a4317819927293316a32846b290e119a401c22b24224f623fec1f3264e055c40186e30ffa224c3a487710ede331405182d903f614d4a4d808928be530c07180c301ee2adc55f94b11571518e0f9932728c6055a643cadd1a4e321aa32d03308024402a31c7c90f1e4fbaa01d3ed0c514fe63238a7ca7eb18a42f581bf26b14fbe77d92c98ee2114605186e283e711440f9815725924f766db93cfa2ce2ca40b58b50a59307cc0ab8451279e28446a788030ffa4b229e7c1f302ae11442218445297a4e3e299930d29da2cda94fc53327f132ae3c88caa88a307cc5588aff15ee1ab40ab845110622a7419f8761a32a2b82228c1f302ae4a7c44984511a9e36dc0ab88930fae0c944fe876116525084a4d445183e64a7c0ab843b087252f46db845126194e362e0867b16594c3659493faa53f07cc56152478cda1a8a73ac3a9047e0cfc73a523b867e209c2df85c116f22cb433d8ddc943720c44448a9f0f62338204bca2b012e286a8ddc1071429443600c801b12cd3ffe6888acc9b772cb4379437d8de60df44134d11a9de2bca403d32f18d11ffe2e088a883e7055c3e487ff03e6200c403879116521e4c688881302ae4cac3bc8fff0d1e36ec86084391062119c23594c903220a24316876b061943068608c728ec3469c2f585e70a0e18343b081db21f30f4c23650c1a20245d48194dbb833211ac21c8dba9fff4cac44484391f262cdc6ddd1011b7645d46394f93832a18bc2998c731edf006488644518cb21142688c15703e63444594816b16a23dbc11cc68f04713dbe14b862e9d87110c70a80889a2307cc3c887790ffe33ce562880f9f1a2a8a228c62902ca08c69c7880483e707cc86081570f9207cc449932b2aba114462c80c10ffe2d3c1188e2b166e203c3ab8cf310fe31ca679d3cd0a1a178a43fc017220240cc80c8967102310047c9480f82ae224c3e4876113f20cb440d48059ede18a2118c15711262d3c3e4932b2aba196498689f90eae16a44fe932b106222242098439269620120f9c451046230d467981f28bcb3b0ca9841f382ae1ffc228823103e6203c71586912aba1a3c5a787c9018220443ab94032aba38ac04491bb0bca526a408c7610b5a206c1918084901f1f244fe41f382ae08c45a787c908a21ffca9588891df643e40f987708463114406081570f92203c11887611a221a3c348887f2aba3ffc71594fb010a0224408807301ca17aa408c811253e0ac49234fff8d221a3c908861f2886379a688ccf3101e114406081570f92344491c862929f63ffa118c157111a1ffc679845101821f243ab923b0d1e1a44aae823113fa38aca01952501124a7c03985e582d203942f2819d0c02078294fc2b1253d48ee228952519e603040ab87c91a2248e43148fffa81a3dbe9ac85ea9a23055c44687ff251633ce22881571ede484494d94811c562cdc348955e88a3))))) (q (q (q (ReplayFast.packedGroup 6 0x2aac5569199154d32a655e8abf157229e435683fe85370a6c3149239166e189c4318b390ed605940b4908d0032093499b429b9f12055c5a9865b0cba216c11280c11f4a331404785af240e27c4043836f06d2037c14d8ca8998b0894a10828b002e4c42622c83102ad286e112947892db195c31482312472189c0b2852d16725032247c7df1c850aee3f0808484ff182c93a40cb8196123c3a882bb02ae1f843ef87b10e1209fc4db89fb146e2c045598c7314e2067c842883110ee220c54f8a1b067e0ea411f8b63222e1bd420a84d31aa109fe13f80cb091e1d4415d81570fc21f7c3d8932703e61c244188877110625b46f286e301464abc5a287750a5a3314111822b010e01cc0b780e30186042c622944a998b3b7466293b924fa4fe25a7d2391a022d3a4b6d101012a006c00c80171252553480c893f006e008c848883110a2419484291cd0f020cfc1d48d39143109fe065848f0ea20aec0ab87e10fbe1ec4384827f136e27ec51b8b01156631cc538819f10622a7c19f823f075233841c28ed51042041420a89f484ff055c065932705761f7c3f0848f0ea207cc13f883110ee220c6f286e301461dd429692af12da08ac79a496d998a18c47f9896d0c5133169d78cc510a9229e16c8b4484ff20148808017242240647d0827f045640ca247c15701964c9c0f98763114e1c2413282bb19a2123c6a9c831153d334699381570fbe1f840f98763114e138c4f88cd11bca1b8c114821d010e05bc31486311aa64eba6f2c77922321d9c42881650c6218aa6a9c15708764c9c0f98763051221443bc925f0dc60874148910f08ca14b40eb807299a3006400b8de52a9a08a46684b4f8a6a48e4a6d92bc914f0a24a7442bb81964c9c0f988a70ec622f415d815710622a7c4538a7107522c0411f8ab3067e28dc4fd89b715c62d8c20b84150b6a0e14082882713eb1acc35a88a9142a40842fb48bd96862d3c40248a78576055c0f98831153e032c993870904ca1d4445e85b109c6229c247cad51602133458385a1146e27ec4db8ae32322041c0808105288e13c49bf848f009a19dc59688b70de61ad45a348a7968627d215dc157019620c44538e8f0ea23e4c9938d53057618c49dc86270c5248e42968fa3011a4d6478287790dae43227d1d2c90ef21b5c88c917502ca064c1b79032857721443bc876f0ee24b24371852d0a6a0ac415d808d13d23c14039808901c60dac06183c9022d354e45381f30196055c9938d529f27023c04885330ede44647c98b369d1f032c993815703e622f427189f1114e1d8c6a98e6d1d1e10ec21c8de49d1f055c065932703e6229c6a98e8f011a4b243bc8d331f464462747d32703e61d8c0ab88bd09c627c47368de51d1e189c314852d1e0a44643b5819129453c16422850b01113a3e3b18321264e08543358199032a528c232862f0ed6497a6f2c019002e5534aab4d53914622249f78779261522f6048853305161ddc3b782c10f320084270c5b309c222f2453c0cb264e229c6a98b431009354e9938b4e9777284c7854b4f96863fcc314850d0a0223da5a1c65924224464a078fa0914f229c06581f3264e1d8c2d884e313ea0a2490849f58c52201447bc165223227d4a7d940c914f032c993808f100a1ff6908828b8a6627b2144c2271f41054e21d8147a202025400d8019002e47344ea8967067e4662065c15702a62c0457c949b02a62acc0f98b070eba09943ad8157028e1ec44188a9f067e171c5808af90d5a28dc4fd89b709ce1c246758f95251e1bbc26984d116f2091406584171aa6320c1d58a891642295a065caf9146e27ec0658db30efe24ac250921a828f054c5808af90d5a051c0f98157111233ac9fa865529da468c5624153828e07cc3ad875d02ae1c24418815316860a243d888830fbe1f849aa88f7299e067c14586311b424cb491c86290c4e2f9c947816f0eda080411a8f0485171c2442a88511a52100c2028bbb114e2b6c5408caf272a0314148836e851307cc0a9870902ae051c5a188310eba22245a79239166e18a431381bf26b214b4a40935b1df61de43d782e110a60dbc9d193b90ff9054e0ab81f329de52e43f08e8f033e220c3d881470eba520c0a98631247218a4313816f02ca06d4296876d010e01cc193942b051211b20a9c2650e1221540a9828b284639ec6f24153878e054c23348a78f621ab4947877b0f0a54043778a2f153631dc26988a69bcb2aac4eb8aaf142633748408be70fe61fc416883150b323792a41c1570fc21ec40f9875d0e122af4a5d8631247218a4313816f02ca14b43b6948300e65564a1554b982ae07cca778147111252e421c843b1d1d52e655e9509037e18a431894b8aa1308c431894baa9df023c11886550fbe53b62998e38a99f006ca405355a6aa2d0a70bce1700e54d5655e86ad176e52e4a809354a99306e40e1814ca6ab2a8c5af877b17ce486c8ba8549142e4d5455c414782ae21dc0a354c38efe1b3416587f2a903005c00c91272a9a2142893c0170032449c4b34147828e055ca408b0115f2526e3568831295d521e0838c82a90307cc45181470eba055c3848831169e18a4313852d16864d6c7118667284b0f1ca0a4b4395fa2d0c579535b91ee4d6c3568af5265a39ec9cfc3c706d54d6e47b8b5f26b62a5ca568adaa6b74bac685877b0402) (ReplayFast.packedGroup 6 0x46e2236c397291211b45568b0115ba2bcc9a38a83067233c2236c0cb1136212c1cb9489105a18a43138d3b1fe64d543028def08da18245715355a946526a7f9c89b10963fcc9aa8605065a4eda7f9cff329372be435694ae9fe7526c7f98e5715f53fce7f98d2922e5526ea4d8a7c88db191c57293bf065a37f423654a38c8e4efc196852d0a6616b440f87671039526e5718d29154d522644d80cb0796212c314948929270dac079c0bf032603caa44c36b02764d640df8468a90729cc78d8a5ca9032094a24cb7306d50e5e1cb889b285950ee05187749fe73fcc53d4397872e50b64168ea395462b1c7518be4a8572a847f98a90872f032c1cb832d07aa4e56350819908dd1a86594866b0ab2207a1cbc0cb0d4218c41cb935507ae46e29aac84b0c0a46e69df8f0f265e54e245ecd3b0c13466457c43978d42032c4168059072e0f5c8dc4397905a34044258609072e19ac98692fb0aa61f3431788bd27264d067118144872f076c0cd846908de05149c38325072d1a860658d010796212c63a86a10c0a01548b28b290cd64c3495e85ab09ca1452350c3cb1a021824970806f0f26154c8878775003a1a841c851aba64236e26d8c4cd0b4236c285dcabd151e298411f90ba81974e5406550cb9e1e2ab272bcad71d762d923d4d0a3157d1cee3d98e57156d113e17083688197032c39d875f214620b45518ac71f6e113a3afc8950f522d4c430473b819620a439d8aad16064d546138a988e77032c41480cb21961d3c3a6875f0e761c24a4450cb81961cec3af90cb0eb220a49a050cba72a1cec8658b0715f22b5458784cd13b9432e3af93550e764cf48d590cb0ef63424a0cd1751515432e8658b08a81f005c4b351ab95f64fcc8d54a0187422802a03d3f116114fe61838262a7eb2c1c3d98b0ea7e72bd43d98afa92f32764158897924fd4fbe0479418a7d315843d753d795ca49d66378a588ebf032c414875e907f08ac7d0475f907e4e543af927501960f3c3ac873b27ae40a49f180c10c4e12b43d785e123fd4f5e0658759079e1cec80b93d727d24c94a3d53e99f7a039c96b9210a7af27c414d84e28ebf032c414875e9a57011c0458d2a8ebf1d7c93a53a3a3562bea3afc73b0ebe032c9d180c109661ebc1709448a7471cec065875f0bfe178c2f4921101ce21041b482e1043e531ca3d536380324d8a93ad275272b20a406552c98c4211a293ad275107f1cec065882d0e9e1d3402c9327108220fca6f92ab280e1b8c111910f0a6614b49648073011a022431080e302d2489408b80c2a5931f8c964537f893a2b5a99ed33d15694dbe56a849d288d49d693a873b019620a49add42d160d443600b910ca66f4cdc57d5275a4ea032c9ad882915f54d6e39d9275019620a499b5355905a032a99bcb091f4e2b9293ac73b01964cf492fc82d222d481e33c8e9d152d445e4338d0921974c74865473b819620a439d8f65960619e4796c82d284d322e24e919a8e77032c41487530eaa1d1c384873b15ae13344168c8a8e77032c39d8f2d15651ca607683d10c061ca239dc0cb0e7620a43aa87471eca2aac5348f0f105a481c54b8a4f219310649f94f6581961d4c7b28aa5105a445a7b2c6ad01961d547b284cd14be20b47e58a8c9ecb032c3aa882d219213343568fcb0e12263c50789d30cf23d92903c0ed292547c61b48201172534460fc80448e77032c3a98d1122e620b439d5173954e3fcc552473b8ea61cec88bc6791d3a2a4239dc7550d5a1cea832c4cd1f951cee384873b192642446838dd720ca43266138a5ca0cb1ab4a8284cd2a023f2c3778a0f0f7a2d32688c0cb0e8e1d4c56686791a213fce33c8ccc9e6b4fa45534cd587422a1a45ec62722e618ba118c1011339032e11880cb02ae22f49948ac2917b032c118932702ae432491c8b370c52189c29688bd0fc252f40b7816520c922f60f98cd50ec6055c86486270a5a18a459b923901962c2c11893271fe61b5c88c88bd02ca2b849f6864723f533560ab90c90c4e14b43148b3724723cd40658231264e33543f094bd02ca0a240394cd58a5a3fcc88c876b02ca05a4a5e89c508723352864cf35019608c499381f302ae445c864876315622c2c3ef87e1297a10ec53791f10c62329c6808b4f230a139413f81d927a20f2443b846ca3e348447d0820105ba08ac5438b97073e0eb423281d914a9445e79a8231264e032c0f98215168643243b19117168608543188ca70cd62d3c0cd84e504fe47c48fdd3d11615445e29993d6a193032c11886311e6a2c2c73693d0a0cb271403982211f41408691c941f0c513f0606b8fc08463055c1188ca91e693fcea068f0529793cd60658ac28463032c57b81f3160a2c2c3bd875b0eba055c7f986290c4e14b45619021150e54b41e382311e6a10ec0da90c0a043032c57b81f3160a2c2c3bd9019a2ea2ac27f9c0cb15ee07cc5828d859b0a2c2a7d1c7ad04421b8a7c9cb5310b63a3e11586e29c8708a48c64d398cae2012668caa7265e174a297c08f26dd0a6e047801f0a5e05d431740cb819607cc14d875d02ae1e5c99386e3072627a45ae87708537032c14d9327051250ea14dc1570536032c43b8f88998b1ab455f429b8196055c14d8ca9911e3e22622c54923f525b654086ad15050a6e0ab80cb12da07cc3ad829b019625b46228d3b1952)) (q (ReplayFast.packedGroup 6 0xe5c74d8e990796318c5de8e83130a1a640e381bb08c945ce1ff89f9169e445c8b988210796191ca24517390521ab41e5839715b6018e3c795130e8e1b7434c942d096a071c0315117872e29dc96788291e5b2a2c6f8cfc519492d3e1cb866d169e20a47968b02969f4d544148df1267a20b485188291be20e5c336957d10520e5c6f8866d222e2d3c61f874d263633a45af4c3f8b6a191c4288c3f0ba1445e88b93369be320a41cb8df12b022ad4997866d22e655fc9b84df1905a533c2da88291be21d4c6d2942a9be353a41cb88291d32115434c858d0afe162444d83cb1c62212c6f888150656477c8fe930ca3bf477c2af92c900e553a644d83cb072e071c0dd8468a99f20a44168ae5072e19b479a886ea6ab0e5c3368a77259e2a144148ce915154b3e4148f0f0eaa38c2750c0b11bbd27e64fc8aa29d17520441349f9872e20a4416866d1d422b1a4b8ca470b6a2d8454743ff87fe2ac457f8ae11d1625c43568af7259e27e474c95690f2e312c732886293f32bdc1a493291616191c9e842ef8fc2224c192878f05de27e24b8c3ff12e14b3e1ff8ac29a9b0f1496747a982d2067212cc25910950ffe74583ff1a9a1ea46a68aad29d22c026a6c66d06921ab44148d4d21464d5455a8aab10d61ecca678aaea6ab20a46a686ad26aa53bc3368f992afb2c3c9fa886aa6ab0d249aa87531c623c3a9aac66d06923ffc3a39354a99f1d1ca674e3191360f541968df10d32071c7184fb18f2e3e3c6e4c0a30ee135364148dc91a9a3ec45634dc9a91235361a48d4d15891d0640e8dc9102d0ffe3a08add07fe2ab23a0ce8b2afa20a43a09583267956166848ab4ab070ffc414874129df19b456f8ce915c91d0633694ef154e560c522957f0e81560e8909581905a2a32abfc3d70c0a367aa77c82907fe53ba9afd35f14b153be41694eeaaef005c00d9576aafb2a8c1ff8ab89c53181402987591d9e1a640e281bb1c5155ee00b801b003225d2abcc831151d55de00c89d49fe722547f955758ab616baab8d40d02ca4462ab1c327044e2ec2a95c4b500e5351e28c8d470a353a2e1cb8ae115622bfc06583492ac61ab457b952b2ad24ca43cb8f8f1d163c3aa97cb4711d624aca9785430b42128aab4cf991615558e1cb897192e22b82aafc0d70c92174aaacc9c72aa62d2c7bd955781ae174aaa9c77f04262e42aa7cb0b24be2bda8dac02b236927d641089f493331c444cc51e59fe247926aac7191aa9378e0298de2891f05bc24754298e6235f2952d2a51ce1186e2db861aa6030e0c08381052601410e7719042a1431dfc8504cad9dc632b28e7cee3239d033677680cc9333471c4cc53cb803650d239dc70b0e7539d638d8e7493f3544c4fc4e419c8201ca6d1c1731b45378e300942889d300fc2744d2ba38e378a285c0411a55123e247850aa1031c2c8404bbb93262eea04dc09b279552a621694a8a0f7006c83d5201847e4802aa5c70d1d9500ce1a4803284831ad412051278036449a9c7c68f271d3e4e7c98c48aa0b1c44a8254dd81165372963d2c702914bae38f92ea9cc31c8473051898cb246227ebc06d1fad247e193891ea8bf05aca2f504f8672413a9a5d34b247124de1d7893697ef224c5fb55498cae178a8fac34926c147762f091f4a34b06d48ee4487890e4692a9fcb4b18ee2c9c1208b46aa7320c454e4bb187a62ec2a97c5b518ca1a8c355867b03a554b683c84a2aa570e5c56142418f6e090437845218f6a2c9a241c4830bee19dc290551590d61ba48ca55138f1e4feaa6dc0ab2035497e3cb86dd12f3497c36f439792f20e5ca6d8fb1a1462a8c7db90a31f61364e3cb83930dbd25e6414839721462b1a1ecc3d90f2e364c36f43d987b2181441680531c1a428c304865b0cba2d4c42d952f2ab616044bc851b18b61dd2304c6050c4e32043044da9898a36a2783d33314a64c74783550fa8c22a62a70cae516122bec5818db115ad536e1cb94898f22225442f53a5903e2f242d64ff38f42217a38bc7170e3a1c54536471795a21c5c5314eff98c608a415382a30642098a1cbc829291250bc41694892a1220b41cb4b4f90522b944168b4e992317046484b4fa9b62a9a1cbc0cb072e3fcc9d283cb105252245818ab51d762b945848aa10c8e543c52c8eff169e21443bc836b06d21b7406f822b044612d4a704eff95ca191c51d89bb26362b5c33d85a11dfd543e19f8a3b13fe26ec3238827195e425435986b501922d1aa44c0cb072e3fcc9d283cb29124594608866b29f7157436e53a5905a4e92a74d3471a514e96a748ab3153e20a49d254e9a9d220a4a7d9509156953eea74882929f6542633c8132a9f72b947cc8a8aa9df536c57254e99fe60e5c0658829299f1e3c36e9355299e537c7878a45154e4ee49978c6514ed537e44d8031065a140c40f54db984e2a4aa67c6050df14d569aa8f9ea9730f3c5de4f9f8f1e1b7436f937b1f3d528e1008370a85b1e3c36e86df26f608ac111910ea76f037c1b553558f1e1b7436f937b044e08748874eff8d5621448488ff103a61e0477f525fa6f646e6182943a9fe720a4a164d4d9572191c9d848bd833a06e40f0460998b61444244858309c911b66a68aa0872f20a4236839716b111b61cb935b072e4cf41e1d25f266d0e5ea168397291211b41ea83c307ae432c9df88bd0c8e) (q (ReplayFast.packedGroup 6 0xf2c1b580c518960f0c4208af90ebe2b521e1c3cb06d639bcabf80f307f20f0ca79475f8d5a1c3c8f8460990520cd413083d9189620b4304875e8787312c44d832d0eaa0f54718939507864a6c314807100da1e540b89167103e11bc03e85ad16ea07723afcadd15062bcc5809347153216d43af460987b220b419a8261106e004c304828114fa2b6c5328a9307420cdc691957f190d348e54986ad20ca2b223b0c337104d18262da83d9105a0cd41308c4b106e004c30486471a461d8433c8a8b1cae3194abf8a588ec3333444d87612afe1d4c32385b526be32943d88d9906564c1497d4761a8561d8453d4d23952e2bec33c9121149e55fc7ff46098b6a4c84691957f23550f66414860904c20f2c1b580c52146399441683d89ccb38cc714d347195d0f6613086091c660f2c1b580c507b221063238cae888f2bec9f98ca487b3098430490a3066a38cc41b80131cde2be45879321160e2a7c9fa870b26de210422394f307b20fca691ca9f1083448452b460990520cd413090a31c6650bc323882d0c122a2c9cb94e1088e49d2304c6470b6a18245418af315321d7e19b915a8c13504c6848af50ec22a12223ce29194e182219ac261106e004c2238e6f07961d7c44d88290e8e212c11582232a263edc3c78335260e20543d88ca5138639949fb475f9052098422383cb106e004c1b58e6f04564e14a8680730cce104c217842d0336447c350cbe52585111e1308447106e004c3a393c52a263edc3c7848d22ce1b7c3508f9f13d212ac9148841233655dc3af89d4908331cc4e4875f885e3852350c89b0e8e0cb4a6f8f37103d111e4148e33106e004c9c284471606542c5f24447906e004c9c2950d088e20b42098dfd15162a8453983371e41111e223874f187d111e13093c526b50f662098872866b12bc223950c860f0d0c4564261906e004c13094ff10520f64130875f1a4620dc009882d264652b419a817326e20c1c0478da301c60da441e884126ae0fd419786a126a152b641b801307b20984991882d079e53c419a8e6526e305cc22983f49ccb0e6c732532581be042c0614335906e004c1309323105a0cd44e853238f9a0af497c43358a6a098441b80132646023c1cd8334a647006c2298bef26190986414826098eb221c99b8084910f2d4400c934f26e10c1ea79922884c3348c41b801307b231d415f888703fe4c8c4168261060e0fca443c83700260f646918c75110e0afc10d821f2a3655049f48555170a3a6c94d4887857e00741f9932507f205ac59c8391110e546a63ac83700260f6441694ad298e0da41b783d101e60fe41fa82b7057a114c63a808f010e4d443f180e3299f085403954c7906e004ca67883700260f3c1128c7528f605cc5be8e6522860e6c34c4b7d8f5e4fa45be4e6582e64a6c317852d2a8d31d629a8c750f5e4fa42af92390d6e3ab434c4c758a6a51cca6383051cca31d2a56cf89295a20f41b454ada95a533e11782e1110e332aa56c22516a6218c3ce8e40a9331e8c6f64d239052348aa28c06d04562e22691c83700260f64416939b0e8e544c7db878f22ce1b7c111822b1a465434039844708a6021c0718da29a4714b4257855d1a4627429cdcabf1582342456353858f3214b4182949728e63994291862f02e65262901c36906d608ac07480729a271d3468951ef8f325502898c6e301821b7a7b1c71522611cee87484d487b320dc00983d924061cec55c8ac510521ae45638f63187d3fce77186a30ada47bc3e1473b9fe61cea901cca524051cee3cb873b2735480e4148ac6a3bf13449015117916e31dc027820d04ed3ede3a38fdc989312347ee473b911631221ecca79157a2ae48ef9385157e2b1c4cb89db142e2b047db85b50cf20f6453091bd10e633d43bf955f0cf216d42fb84d316961ceca828b268e7706bc2e643d9957e477c5608ab9270a2b1c33c873b222e0f6452391211f5d50b6324940f83a21a926a3c70b2aa518263ac80530c0a351c30443d98eb238a41ec5385a22e222c7c45355888a4dc2761d35526e244345a8cec302e62d429b8c1711a5a4cda9aac443269e111400d940ea66f02343489385263714d419a4ec38fc20af476185350eed4b3e4de84d4a3bf1d7c88bca79158a20a45638ab9157a20dc00983e3157e191c88b8fdf9fbe2f9288bcfcf13b6285c5f28ca505ea1d846054b4f90de104c70a47618b6a46fa1ffcfc106b50f0e299954526190bbea138b028207041ca2840638d5a3692009c3ff00c62b8457f8a8705de2c3400981030d5a2bdc1e18c3f1615040e03182ef161a2ac41ff8a87169e49cc00981031b262b842da8b0b1d3a191c54e83b91d15040e5708aff15ee1d845858c4b02051d862da8fcf13ee28cc4d9886f138e55ca177cb4f00c654e4558876126522bfc88b82ef160a2c2c57091df0cda4b260658c3ea3bf27dc51989b30d6a1acc2da85f922e704145a3909485df224c3e4951326560bbca5e5117aa722b84a568ab08ec354e457f833f15ee1ab43b04b4f80c62b0a4fcc22918c60bea1e1c7970726364c99386e2872f2d4c31442fb854e0a8c17d826280c70ffc4fc90a3222e0f2c0318add199e22ac657406393f20ffc88b8b4f21460e5c33686ad10520f0c57c957d0796018a1e1c3ff13f22d3c88b917310521ab41e191df15550f0e41483c323bf) (ReplayFast.packedGroup 6 0x56824bac82903422b4c2d0882f15fe1c546db8b51156213347929269161628cc4d9866d0b8e13b44ba848d150e3dac9ec4975867209a42d08d290c9a192c38a84cd094b13b47f8917511821dec46984a484d31acc86c41a19e4a20a441786910d1e19b40d087c903e6224c41895a10e824734ab480172af6006404a832d127e24a438c84cd2a4602d411f848d17fa300c88641a1905e1a44347866d034256bc04b82692ad2005cabd8019213624a40118831099a3774634894f0f6a473441085c1020e36ea134c1a12b5e09a4792866d05ca566c8298c0512ea18c4908861f10a21de4a2149759e4a566c3f088290d221a3c9ec8e7d2b8621144ba80e70bce41fc30655c3a366446436d95c181de0dba602c66d10523c940d082e52b5e566c82987e104d220bc60293d90c62484430f885105621de43b94c05891a56bc602546fab5e2abc26685a119be13b4515c631091a4f62134c1a12b5e3c94348868f0cda28acacd82692ad2440400b957b003240cc6398f41212224fc494803700463774634894f2b82426a134c7e105ca3c940d08a2b2b361a44347866d105e183c04b905304d2266c5688a7b154a42548488401067234a48ba88e30c621de4715884512ea029c3b8946b855251ba952d46b07d909a63368f25034228acacd82e520a620bc04b87e12b8656cc134863116864a92ad9c48d180b025c60280b510623d5a134c82f0d1e138c4f8866d105206847928a2b012e566c17290532b861f843488c05099a31a441086f304d21de442295b284d345d44298f4121222a1420185a1194213c41348b48ab87264c4eb8aaf14ee3d042668ddd213231a44a78eb12b8316843da88210b821aa46a081a32a7d414e4fd8ad5160e426c2668ddd1d6216843da84f10d52068c0908a0894571a44347866d16a255a400b957b003256d401b8719004613346ee81010b42041c84c87b50f6e3ac482941a19e4a20a441786910d1e19b42e38867135628ac5678afd012a337c39585a105ca2d443f086312b362ab45808d8f0c963fc484a894f0d5224e4ae093d9091a13b42648a050f8a06940d181a10fe217e4427882507d557064d58a2b1182234c5808a832b3a0ce48ba87790ef61294276877109920aa450281a507d13c964148f25158550de81484bd0ee6155ca1b55bfab4e1c6438d878f21fe298aadcc23517f956d641891cc9e4b3c94246882f0cda2afc55b8719012e265c05a95789e4b1a3c79287c9105e20a40f995bf186a1a449ec95b52b7156fe32c92110caa187c59485ad2b7b1dccaddc2d7103156e627189f1158a203c3bc955d010a56ce8598088a86f0be440c50b3a16617aa792c829158619b455b8f250c62337c5604f2590523c949ec848d105e2afc55b87190cda025c4188f57158230a405a4f25ab6619b4adb8ab7286e3c94318958d2b63337ca115437905e56dc55f8ab70cda123441895b09e4b20a4792882f0d1e1a44ad995b718ce14b415d84e313e217ac56280e101d6203c0398779286e0212adbc6910d1e56d65a88084ab67195c43c8860ab631c6404b8b171a762eb47ab80b58e3213346ee894f18d213b484c80b5020e20842b68dba9eaf3d5c54d55af8e261c6456855ad84863242ad5c329044a0a9a65ac591196956a611086deab4f1c3438c8accab4b2d24650558b863e562aad1c0ed06e156863eb8893064a1d029a7c329054e0b8440c42b980320ae49a783f2ab3f0f345de559d95061004580559b911e3e1aacccaf91512452453855978e562b32acacb0515ee342c58555938e422bdaac8cb070e3e2be213dc32708ca09ec171558f8daa030261ac88d1869280657b8b0b14de2ac454e8a01150d56365838cdf15a9137626e801aa16742cc2f14d8783b2361aac5c5ad10315626392872714c5561e1b782d907f1560e2ee80c2a213442430455698d1e1a4400d5305a60a2d4481995538d1e1f7c94f5547802e006c02055458d5a3f2a61ec52f0896020461e431b85620c6c186554181c217a24cec33f020208fc4ce5539a0521ddaa8dd065099a2084644550b8fb653b25c3cb871e7208b403884baa5634ac41b554ef8a6a343a4b8c971157153a63ee8776853718bc3138195053553862ac85aea9bf437c2fb54c7952e0a0c52754ad95162a841418a58a857087c33354138422298a9fbc2b70f2a1dc29e2c70310314e5e6cc8da289bb137459752c596a6197459c92c4a1c72b6c8718afaa72b20ac130538590de2b1a9b8c2bd07e54dbe16b83f2a6bf0b84119535b8f1e459a9abc2b722321dd29a6c057054d289619b8a24a66f29446848a52a6471b8417086dca6374c6c0b88a111a5a021a98dc08d011e4c6a983c22b06dd4c160479336a54b39eca11527596121dec57d51f180de01b43d751ab934e27ac5138b4c82b305645d84fff95122a7c19b8a89153e295c7cfc3a319cd3c8644b92a510c1395e1918e2984a60a924fccb0115f21ab44fc4d99a69a0fe2691c81f102a0bfc1974c878cba1e9a4fcc70f17251d7e19182a48e2f16e42ec80611266128a304c5190a2e155c2d744c38e9e0f3c4fc43d98e2e2bf4535872f159d0f0e32e8b5317ae384219ac55f09850986414860904c20f2c1b580c507b2312c19a8e2915b90cd63048261106e004c737833507860a0457294f31bfa0fca1e1c60904c220dc00983d9066a)))) (q (q (ReplayFast.packedGroup 6 0x20a401c8ad31c7e201247bc82900722bdc5828813034230146c2844a902700e44148b512aa613869aa94bc894b2bf45418aad283a2bca214c4311a4100e60d0882f105200e43e481f30852138440984a50f1e544c7ee945111921b7c3b89409298a3c140514813811e179432c92110caa2ca47d285ad10320b5c16e8b4519f6021a14dcfa5012214cc14d808b0ee6200e07380a306dd138601c87c9105e20a40f9842909c20684252808f0bca19649088655165216b4add87708bcb48e431386290a5a0594594940c89c31e3ca898f370dbe1dc440c80a3064627a2252c039271e00e4214882f105207cc0d087c908961964908865516523e94a1085ad1bce224c40a444ba4724f8c402442983420c763e48097a7ee54c201cc82f085220a401c83d9162a56bc5de83c7157d00e621488290342112c41780cb063a138425285e51062067c04b88130072266c56889df154a2a4484a833f156e166c83f8a488b3704041d590ed1ab113b65158d0a807300e4276848d10061b82276c6b9012e3d5c6b789af155e4c5c05a909109da1a6c2cd885510a2100c8304039812e00e44f989af155e4c5c57a8a9b17fa1ab419f923b047e090c413916d220e32444da403991ee30a484a85a100721334276848d27b218c466f8d0b0cee2a5c6d987b7048a1bd247bc34913ae51bc66e8aab151a133433b8ca121022e445fe8d51059623ec73b4813905e025c0d0831d0852112c27084a50bca26ac5678afd155a425455689ef033e20c455f8a99067e41fc5288101075643b46d984c9220d1796065957b002e006404a801b099a008c2d095af09da12344028631242221449919126894b20a40d08429089620bc06584a509c20c745808c73136e28dc4fd8ad5160e56bc0cf85a1099a25d4a2384f10f621ed43db848d106235446d993d9153e22ec318921116861aac1618af90d5a39847e58c7703a20132252c6571b2648e49f193d888970c740d0953100e2543422284312aa60212220c5a1232e3d8c35692f31f2a1bbc1738c77099636ca214c4410bca20bc0d080cb063a219c270844b0f62204c0cf88f72b5e025c4ba84a513362b4453d8aa5212a10048ba8d2911ba1de43bd8631159a18a436f81510402308c827919d05da10a2252d5af0f62032c2e38a332b5e025c2528a8528464c5c69e909b22ea2bd434d92d8894b42442d08c290fe21dec3c084a50b42133496d44a5950213348ef84a494671ec455784cd1a7a16842768aab091a379436e497595aa2c1c2668d3d0b424b6c57c48f7905e06842208a3290271ec406580952af6005c00c801b18e656bc01184cd0b421fc496d91268897110427088290896179441781a101960c74418881312ea10ec60188f714f631d455248f7ab5e025c69d84e30b622ddc63a8a851316168484a84cd09da123447b8631168639ea47bc9f11316273c31490b311ee021c4b681e51922209a63ad1751a521de4318876f247218a4296940c96ef56bc04b84e313262abc53b84cd0b4213b424689f116ee18c49088b43058621546978cdd155610241328ca12102126c5a44c038196204cad78975012e138c4db8ad5160e2acca238a9f099a12344f88b770c622d0c66f8af90cee1ab491d8bfc96ef189c31485eb0bc642cc296939302ca199c0788141281a0b7c2324975a20231cc81991cd28ca45d48ce87791e7a449a270c1a1105e2cdc299829b0caa1382409cafd150625d4556444b956e20bc0d0844108962afc40987b101962ddc5518f8d275e1de431892390c4e18a4296816502de01cc04395a91a7a2af25bbc4410bca2b12409c31d217e112e22085e51052228c18e81a11062222422581bf251618a22f2c1a10cae3e1c31492390c4e30142968165167221dca064441834254c40388813063a11043ef8c74888320a40d0953116ee228c036882f0bca222488c82df05c2111494f82b90eb6551c03e82a108812dde32b879f10c50c760d0882f105202345a887e1063a30145bb8439180618c490894210f361de458a8f2510a22b52792c08d180a37ac42890529bd721445804c0383421f845a8808d012248e43138629100a14b4ae18f0496ef20a43f081a1011a2d44417831d180a20c417288a3157e2adc44495af1df61de404b8c0316ee2b042b58aa3132e276c84a8dbb8cf636ca5bbd5af28de265c4ed8ac1151e426c6ee90950f6a2dda601c08d03422d446028ac4863b2d44172882f180656bc04b8dbb2b363c9418e899b15a22b544ef8aa50cf619dca69431d9e4a06843f08dbb0872566c418882f180656bc04b8b5105ca414c18e89f3135e2abc5429423153619ec33b9091080245d43258b271bd6467218ec7e108722d4486c863124220c74a1082b10f360c3473d823517fe2aaa86ccb51011a0684402848d1add414e0469447099a1234402921116860c741588af92b720c32792c1a11b76566c4188c032b5e20bc5a880cb05ca414c7928ad114f62a94a729175172e1de43bd82010dbe2b32792cdbb05ca300c0d0959b2b5e414c5a8808d105e56cc40286312b6136ee41481a116a21f840468c051146222477d8d398ef233ca602c6571a7248e446393e2980720bc0d08b511467032c57e8a83155a4384acd883112eb2c04ace8a9922ea46743bc877b04021b7c57941a19e4a1a3c4178829034236dc4ba8b0503e6) (ReplayFast.packedGroup 6 0x145438a8087044a0ad41b6828703fd32fe6008cbf0dea1bbc01e885110461ab466e8af5134e289c6f34cbf95e62bf43bd8dea98032be46008b0098fb4844aaa808709ca087c63e851094670234a7784e519e61c5215cc6570caa20a45a89553110e4d5451982b9012a006c88694bd18e61774356802325d63016100836e825f06840ba8e69105e48440978f2501964c8c01c81a102ea20bc097801f197e39a479280cb180a3d5c85c4c058bba41743178533190230127abc829034205d44178b15007204bc65f86571cd23c9490882c30c621ec43ef8f57002e00fc0cf8feaa17320a40d08175105e00e40978cbf0cae39a47929211058618c4859819f02de47ec829c831162a029c7539053007a3ef425280c301ee42e4a118e7b1426386285cc6ed160e26dc51b8a9f0f6a4412859c28b002d414e69d9053284639ec53b8a4505062a32829ca5715122a7c1d88b669e4b554c9aa8016997f1804aa0412f834205d44179211025e32fc065932302ea06840978cbf027a20a44178e690cae48441618631162a343c0cf8f250f623d5c01f8feb906247ec7dec4a51f4334ec7c6942310aa39ec85c899314ee29145468aab0b3610248d64f8d9a762c1c4db8a3715f22acc52b8a89153e166c7ca83b1228d3d5e58a84a50dde1ab479ecaf5155639ec57c4f25905205d43188657034239a465f813d1a1e20bc32a85af242200e4418955509ca021c38a82b5043207fc11a91fb1d4f3a24a118e7b14ee291454694f729153a2652b8a89153e0ec4a454d0f803231cc00d93b3221932fe41481a102ea39a49089553110e4d5415b91c1260a52f4ada83b1066e2d9c20983f2825f06840ba8e69105e195c32a9211007220a430085e91466032c7fb812f027b023c2998d0e825f2c5406580c50b5e4824288812f00a604f426284e5004214d49a5825d13da0e743d88a011a7612943778cbf12da39de5558af9080250fa519c0392aa6221c9aa8a329cd320bc32a9211007202440468b510fc216bc0658831168639a473b801f13da045c27286232b06144273bc091011a2d4473480cb05621f8401c882929de022442284e505c20b7c38a93db049a10e41ee829e9cd3032c01c86010bd2144407094ef09c905d60d08039166e48e431386290a5a320473490171f7a01cc0ba8e77100a021c417821f056a032c272933503fe145414383689cef05c4984950c82eb02345a881749cd3068422180389cc32aac6f3ca4f152e364e2cd9094980b139428841a180721a3c3488c050342484432a861f0b5e39846f38b2111ee55a400c8017008e20bc6c94e61a42219645a191191f421f84a1d4de79806068460288f71bcb1a443478c73220240cc893917491ef1f844fe41a1980a00e441781a1241a405c7de85eb27fa14d42968c8111ee01cc41f8d938d221a3c01c88290e2a33cc03e80192a8e247c0424cf381120ac49d04b7d9a762a144e78a4114ee2a2453a909516ce271620b859a92eb01bc0368e390f5e14d4a1c41a1980a300c348868f007220a42f18601034236dc639910120664704a3283391389068660285eb27fa14b429a8c030d221a3c01c88290fc221e4418888516fa0684072897500e506862f585e30c0206840448197108a1de46c283df08d233ca6c2c751250d2df6442883110f21f844178c050bd64ff447b8c810a6a031401c85e30c02300c348868f0cda20a458a871516fa1ffc07283211d7a11aa6accb01150645d45564d29a76a3a245204b7d8bc618042f5905d03422df40444d219a762c5c53c8aa321e62b125bec06d16fa2112602cc030d221a3c336882916a2221c6db956918e6005c011893f125220bc60286310cb2484430f93571a163b0a602cb51012a221cada8039180a4c14906847d07564702602cb51012a56d401c83a508fb178c2f58601018a47045b08ddb006a170423e8e6b09a6073c59647ff95862afc7718d3b162e2eb455e8aa30d5a540453c897f151e291c6ed84d305062d8426887ff25e1300e43c8f8896ef098c14f4a2b8e6e4c8a285c3d31cd1110ea9a8fea857300e425b92110caa08ac4f7844314560dbc15c801b0bba142a598c2230dc5110e22191109467006c2854a2b812200e425b8b31264608841598751266927be22289df82e20fd24e2c3b124f126d65838a8508022aba47dc1cf20c523de2448ea6902715242a186a2894b129458047fd89b2122a38ac75d00aa14520d0c5e3235e17aa01cc7150f9220bc0d08813019600e43c795131e6e1dc4225c6df10320be40514039905200e40d087150f92204c41780cb0896023c2f286590caa2ca42d693cf1029112e414803903421c543e48813105e032c225865924221954594938f2b1652f2225c1a11026112a38ac8290072204c558882f0342032c38a87fd11ee1964908865722322c2c36f82010456089c5438a6f10622e5c1d08a9c91ef48e431386290a5a05940b78073223256a44e247fd905200e43fe86310cae56523fec82f105200e457f8af70e2a2b4c0d0923927c61ff4451c7b11a791ff601c81a1247220a4314816f138a189c296816500e60ad4417808f27b202344099393037e503444491b105be0b8445184651fd60f4c99a47158e2a2cdc3ef87fc8e2b23dc414803915a62c142d0882f15fe1c54a5e84cd11f619649088975a232508247dc1a11026)) (q (ReplayFast.packedGroup 6 0x17ac28185e681e31a44347808501060a6407888290072020c0b795250f92483443c883104be03bc80b85e70a06370ca254239965201cc18f8ec881e3020c11c80f10533484430f8fd684bf2ca4039831f102d03c607881e190522b0a078c6910072020c07884a90532078461a95b7053620c412f429b8072020ca928286853348cc8c4949d011103c6348868f105200e4041816f0f9230d4adb80f10cb2484447b8b430c3e2ca4aaa8fd70ee636dc03e8c732a8e028c16b82a110fd0a1e594829884bf3484062819d0c4a34e418240f184be56dc33688290072020c0b78fdd0bd60314418882f01e22b0a12fd535007104e6235813908cd086601c882910620dbcac389ef06d6089410f817303be0f840208043235105d602991a882df1cf40f9412f878a014c72b40f1957e1ffc3868abc810700e409784b70966020c078882f043205d44e280cb04be0a1c14d808f02de0a1431493250bb6442463e80548537005c73387df05364842143c039025e12dc2598083043203c40ba82b904bf0c343d74175803a195c8108174843304bc04180f107b600e425484b304be086441784b7091a20a41ee9355010e0a1406582b5043e0da41b781ff266a177c143910887bb4f2ca5e43db807212a4259825f043212dc0468b510fc2022442287af05c24fb41b785e10c51097e01c88290cae566c431920d16724234077883106de0dac10d83e081e3020c01c812f09661a3c34880f101ce005c3f0883104be48cc75480c30c4a05a40398ed3061b0b8467d425fa422187c9078ed282eb039c01c865724d2218c91981e10f522ce2078c6910d1e00e409784a9096e1234414882f180603c4a1a8db681e300e409784a90966020c60186910d1e12dc41487e10112211441888f70f5e0b7c170897510f222141b4920d19e60dbc0ee846b07b5020e418825f105204bc0ba882f091a00e425b888701e227141ee80cb162a12cc04187b10fbe005c0cf816f050a18a416186310bb6442418680531d4e00f47de430d98ea1292041c25f110e04bc0ba80f101060c3473390b324210c36414812f091a00e425b8175105e03c44e283dd0966067c0b782850c520b0c31885e120a5020e01c84b3231248cc0398039096612dc1458e39002e188c041425f905204bc2468039096e221c0ba882f01e227141ee84b3106234ec12f84a50e2a0ae43bc921b144e142215cc48f2842531212fc039025e12dc3f084b3110e20a40ba8831012216bc41780f1138a032c00e86012312482403980530562508412f82df061a0ae465f49c596a23c92443c17501e200e409784b30cae18a40b48b39091d0ae624683dd162a123425286ad19d60ae418dc05324110aee3938a6c82eb20c40ba42b9a4361b3c4438e1f04221dec5424175825e123401c84b70d1e03c4348801716a205d441482bb105e2c541ee84a50e2a19b477187e1003a34ec15c84390a12486c18d87792422187ca21450995ea269c4f58a81149e2be454b94c7138a425218dc48d096e0ae4252921b0d5a33ac18d93b5150a1dec544431b891a12dc90d86ad0d9e0b4c1009501176e1c5477182e509ce2df4108888706420c6c11a8ea71d121bc4379854d1c9e1dec2bb8cad14a50c6e25984a906360c3415094010a11221e538877b14d91c565578ab328622aaa15ccac105722af43bd8ac4857700e434780f10d22005c3f089fd246503c615d80f10433554c09e40f1905200e409784b7057620bc25984a9091a05d438a9355010e20c4142806d07ba221c0788218910f00e409784a90e2a021c418817526aa0aec417882914010f765828af716161dec687421989660a1416180cb033e12dc58a848d094a221c3d88a33046a00f47c68fa107ba18c410c85098a12179a1eec03d1a763b146978d15175a08fc5038a3f1b2629b210cc21907b928ce69d928f1d122bd44d38a2713d639821eec2a105460c9c1ee4285850a5312500c0cb096e2c54259848d0c024624884807300a6280425288870f6228cc0628d830c6231d679e86ad291e1b3c108936d1c3e39ec5364a339a7628cc73b8a8094673b7469d86ad291e1b3c1ae936d0802387a443cfa50ef2486c5408aab18ea2be238ac71502ea20a401c812f096e20bc25984a9091a527c00c883124d61f844ba877100e607743bc82df05c207fc68782b9275a02041ef84648e2b00e409784b3231201cc3008829096e05d415d882f0952123438a80cb1bcd1c565a888871d86025438a94bc82eb195cacd812f105e00e425b848d1052218c3bc817491ef1a4434788f700310aee414812f091a00e425b84a9105e0aec51986910d1e37943f08089108a1de46d18d0e9bcf44240208053003220c450094210ef2368e252921b15022aac8ba8af89a1f2c1457b8cc915fd32fe21c8abc94671a443478b51110e3b0c6db80950e2b50cc63942bb905200e4097882f0d221a3c93482bb095212dc2468ac3010a0224422877905732af40d0d21b157d05d655e8abf24362b0a097c039105206840ba92110caa20bc0978b210572007c0738a3301964c8c9078c7d0e2a1f7c14d47158b5e139438a4c7d844a33ea519cb512aa6368a15cc039025e2c840d08175105e195c32a92110c6220a415c80cb027a4c8c2d78a331a1e067c63e87b1197e14442ee8de6997f2c542628831197e56526f3d32313e2) (q (ReplayFast.packedGroup 6 0x21ec66548f79762221e0fc8262910b2a6c1d28a8490ff230463b88ad0ffe0414876487d82ba0fb23d4cf1316ae54bc65944d389a61ea2422c33723292016122928e9007080489847ff9b662d1c08289bc8f5319dc7994715807e00ec8c846ed8e561cb4531469189322d3215dc5db160a0aec57a45db9d2243545374305860a2c1457a872515a10c16182959315a5078641481e0872f316c640831f1c761442182c71f2b2d078601c882f03c22d4400941e1905e00e40f0825f16a2032c18283970bb62fdc5628c492335176e01c825f03c220bc5a88397060a032c23e8831187e176a347cbbd14d9176e2da86b905ca2c1c51b89b713f62a7c0f982390cee2c9c25294ae8a130ea41d283ab14e22a24acf8a568a0746443768384894b19dc38986b30d6a22a408294b123221ba41ee447d987e2c021cbcae3154e11f456e89e3143e267c1728adf10622a4c84a82b90cee36ea182c25f16a207841cb830517ee20c456285b50c8e2af45518a8f091f0cfc8ad4305872e16d44178b51007207841728bdd16b242ac41884830c8e123c57a8aab144e2a5c8f2830503e619dc6d9448f8d5a3e9c5af8aae8907526c5ac439784be00e456d839708fb2fdc55c4397807220bc56e8b51154e0784571808d04be2b7c3bd8be71a1645d41008631280629f2143cb89044e01ca0f9c67b2255078612f882f16a2032c1cb882f04be07cc0f08ca91581078601c882f063a16d45a8801304be07cc58a90ab17ba032c172808d0122183c3f08ca910622afc5518a17157a2a3c3568db1138e0cfc5d38ab7050e0d240a18413279229840f0867b116a250c23e8383073e120c948447d8cf61ab42da85f5020a1bcc23e8b2c83c316d48558bdd03c10a1e547833f142e2f742da8a79162e556459392f11ed107ce3eb81f3050d0e5e04680910fc21e5c4649421257a3c141cb448380a630f20a1c03907b6320462d853509ca0c7c288860b027e050c1b5447d892e120a1eec67b116a2c9c499952d19661a6c8cb8f7a863b00e418e4287911a0a1c17e8817190e21821edd01111110c7e6408fa8863b32a455c42878fae2234444425f80720a1c348868f04be0064ab48017007219b46db882f063a31ccaa695b5012a00e4abb8019002e011c49f8929006e01040b7802303e616d466685d12af612347a3851482df16d43898cdf0ba243a44098caf197a3ccc5b0900f0d4a041c2698185141205bc1208ef8863b097c3478691003255a400b831d0046312c042431d84be1a3c3488db7105e025418e80192ad2005c0238041002201f401c95770cda1f94666957b010a4ca421b8977280a1d741e0860b0c110c763478691003255a400b91cd063a2e94011431d80721a3c3489577003255a400b893f125200dc2da866d197a3ccc0429329228a4434819955f02df041426984d1020e2cb438985b50d5a271c0b787b7251d0c3601d88e084bf097c01c8287905e098212fc83104be2d444178287195219b4182c2e50472086632385b51b1e32bc7998cbd21561a8c3528569043108e651b8b01136e2acc1828a9e83c308e479984d10b6a1c4c5d38cbd02de0782182c33f020716d441386b51e66040c65e425f96a200e4417828719520b94336899f143e278c56e8ae3154e097c56f82b910622a4a12fc287105e10e43f0866d11260c940f9881d0b22097a15cc33f1b1e3fc484a82b909a636cc08384170bf256b41c442b98bfa376c0838a3120c6401214cc8ad12c90a1e143882f10620a6214dc7971f1e563c37142998cda2d4477182e515460a644cb8a8f157e16d465e833f020a041c6f98a14853319b4799428780722ae212fcf3f0d5108e63248cd3195d08660d1811d14110826ad38acf0e4a2bca0f0cb61020e041459388d71c8a03642ea8813094505be2688107020a54fc50a877f04121b32078d36515bd020ead78acf0e562bf201cc0830f9200e4414816f047219649088b2901e2224c14d40f18472484404187c90cb22ca47d2955503c203c410c8299010e200c3b8421981e200e404187c9105205bc11c92110cb22ca41438fa52aaa07849aa8f250432551c02385e10bba145a078c239010618c40788c3504be4ec214cc8290072020c0b781e104721f24908865916520214143c5a90a6656f212fc31d010508e60f080f1105200e4041816f0f922cdc31485e5243a52f404a825f241a37bc11c889310622f1444491cd2a46104c21893c9067e440212fcb371052078407880830f92179461a8c73003200e40b7921d1cce48e48198239112620c44448413086221f4880956f23ed08e659b81e101e2020c3e485e50109078601c80832a4a078432c828683c308e4078808317ee078211cc03904be020c078862924721f244178bf716a212dc246808d26b254942f3823902d2022455e955d0ef2068212fcb51011a2014078c8290072020c0b787c90cda1a3c34880f11126097c6db9569002e0064494893f053219649088b2905370cac40b4299810620a401c816f04be1f2441891cd243a0254a928299206648348e083ab16c2376c41285bf0b82134c7358b67165a104c20b950d22010a660418831239a20a401c816f243a02544498299091a12dc88686ad0e1a486c3678779042247dca914299874a487404a847d0071097e0418893007254943e483250872097c40e8659234e) (ReplayFast.packedGroup 6 0x1a5609c810b0a16072c02983d3029603b4062866d0d2a3b3c3a2875903fa224659a86a51c6a2b8a34ac10b0a160764272451384363a5c00c44fd89ae139634a80390d3104e6272810b0262142c09c845f1c7904e6085850b00a60f4c0a580df01da04c4ab0914503b2135c00d826f0642136409c888f112e20d2272c05307a6042c0a580df01da04c4ab0914509ca01cc112931089cb129c28b85130eae1694aba855910c50e562b0866482630f4c074812d83b622fa085c10b025a2d041ca875903fa1d5c07b883109c9042e085812d81da4e7a085c13107a6014c0859225025a0daa27ccb5123220d9c2628aef1c6a466c6fd86aa89cb38cc76b8cbc83fb00e40ab410b872a1d6497b8757168204c41e98053011e042c0e181d9117e03140748c4900e231c427c84fd09ca12240fe856100420fd488741fd838631240e2808d011e4bdc91b8563167222441fa8b3503f931c60e18c49018a03dcab0944f094e144c2ac855b0a9e48dc4318b3516a30d9c56c4b358b6a2d442e941fd83fa2b82448c89d08d10e565a0813107a6014c59a808f021e076477f8891072a0084638439582620f4c59a81d9117e03a45a0810f00a6023c90481bd0386513c1ca82fb0a2e089424480730ab60fd48dc4b3594662d0409883d300a6037c074812d166a513c1ca851709ae004408c83211c510e56a2784a700e60c9c1ca4b4182620f4c0298745187a31d400884db1682037c9114c758e8a0f4c02992df0262042c0e181d9010e22fc26c80e90a32145c2ab8c49a18201ca61ec25506420a9261ac4db1807169428a4bf786ce2baa098c13114652ede337816e974b18cc5bec66f13892d7e295848a96b3390c3a88efe96a338d43198aee872b2d0c1528465072a098a5a1c091011a0c84152808108c92d061e98053117e146428b81db0aae2cde96b8072966b046458bc21b049e0a8a519c3d306d5289e01c86951111284608581d91c3928061d8833d1b2d27be39b86dc938b32cc00a86a3091a36a24dec0ad03162d024bac0ef1f0e21241b5496587963b1a453c74d110717fc7fb480587a244523ecc5b715e11f3e4128343068217ec0f98a148f530dac1b480ef05c201ca38aca1d0ba917ce12488ff120622a403f85bf0cee133c2fb41a98b7a06a22b6c6570ce62aa2297c8a72579142611a87068a073aec0f944e1834a068c1c144a58842521a241c04909e511f6572937f15f50ffe3ca8e81102d0f7611586de87b7006c9b1439182ba406a1c4c73921fd0c761138b88857329841d98a4684ff15ac6e787f084bf1e043e742418b6a0e949158f13138e134c0f98b4c83c3076487c4039905200e20a9d3bb0721051e5718adf1a162b6a09ec48d0bb1032e5578aab15664ee46854039807209fc065882f002503361ff85d0819709fc0f0825f01961f7c299828b0eee04f400e82c0819720c401c827f019a051c0a980cb04be078441781fd105e4b2211ccff125264792065c25f03c220bc065803903fa11f435c8a9f18e6468c1cb850904821ec4464823884832c1c269871315662a7c19f89b7146e477c12093008473032c23e8b0709a61c4c0cf8ab3153e0cfc4fd89b7146e1ae43db850304722c9c07b81010bea129452b86f303b22de40e484712ae10906583871323be134c54f8ab313f626dc51b84151aaa0f7411c41fd933e287c4f18ae3154e2a4cabb8add033e10ec1cb8b1915be42540fe87b528cd07f619f8e1b23be32443ff8b47048a1054082838882a7051c066827f105e00e412f80cb157230fc5624147906200e413f81e1105e07f40a9882f0072033412f81e104fe07f41cb8b1516b20ae438a8bdd09a60c741ed81470c8e466c42a9091033e413442884030a962d2c593842915ea2a5c7ed8241067e4bc412291df22e60e22214c6ad1a162d7a1edc03904fe033424143998f6e201218ec31d15650e5e4498d4e863b2aac7d38aae8573078401c899f143e278c5718aa7152655dc56e8adb067e067c38686ad104e424418e86f30de217cc2f787b107124cac20a889305722b7a18ec5c10b7e09141218b2d1922285433b910711d61bbc0e9856d0d5107f655f8ab90b6a2a3c55e80631545050e0fe825a819b03343ef825f04fe32a429983db106214ba066c83104be09fc01c81430fb2032c06693290f2e1b742468ab91dc232ca066cca91956050c3ec8b1504fe0c7438a87b1151e2f742da81f315460cfc50b8ac1157e2af42698e1b23be4a3c1228b790d5a271c59394c30199050e13f81e104be050c9a5831d105e032c2728fb119522a3c01c825f195609fc0658ca903c24474317841315822afc55e8aa31b620cfc55b93c9072e29820a1c03904fe097c6558ca9105e0f6c0f085350196139455c8fb1162a2afc62d8c8115822af46d88ab70a2a050c1cb8049162e42ec53c427f83c2097c01c827f12ca0e64270427f906209fa1ccc7df0a662cd43178d0102d6533a13fc25f04fe220c214853307321dda214c42904ff09fc3ef8b37042a543213fc97504be284498d803903c220bcabb8c73239a006c00c809509ca24a401b954d138a1ec43e48ca700461c4c659848d195e477c70d80c5137a1ae404287a92a1a40cc3cc8e6d06d61b743b183c904fd271698d8c7307e60adc94d8f6f042a19aa4dec0392aee31cc7d38ec292eb097c4b2cf8929fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18f455c4a3381220cba508c16126ed132e11f84cb0f6a1bd247bc85110aa15040c0922e917f19cc54a4891954a337c55747038c065502380c77d25111a5611580728ab718e4a0745079c6a2bbc3198ae289f745043c444f9898a2fd222aca8d14ee2e2c5224429838a139218fc8b5127616d465e85f711c2002c26a4139aac654aa07ac05307a630f409c860101e904e628c94c909b24aea07ac0f500a60f4c61e8045027208cc03e81d9063e0c9c237431f808a04e402983d3187a08cc03e842f0582042c3828701063e1dda185cae51d761752119c2a505460c9c1194139905e558c419805307a630f4185921d085e04e2185d5631066014c07a83d3187a0c2c28a848d02722ea42178281233631ca185c83307a6014c3818b81054a10bc193813980a609ec1e98c3d08aa07640e18145010e037403984b5223227ba07ac10b00a60f4c61e804508ba117c1528bb100fa53240e1842f0876181430081450146227407a8233027604e4688827b89b212ac28a413b80e62f5c6f640f580da089c07a91510a2a1c0c8d8410b80a60f4c61e8045065a4ba45d8807d03b2042c03682e105b2089c13d846f2992070c300814501ea454409d870309f64d3a09dc51510021dc2085c053008a0cb41e992e91762094408581d900e608cc09c8d1109b212ac28a846f101227ba09cc3d301ba2842085c06f00e216ac11984b518224f1428a404587a6014c0858b4102721d1461e92df027601cc185832d25d22ec4214807d03b2051406f804509b23442214c5ab186a1f442af881886170f4c9db830b168204ec039813907a6014c3a292df187a141c6af8c350852136427c45078e8a12d4253808b09f110a61858b41027601cc09c83d300a61d1496f8c3d1abe30d421484f9810e13e490e80390f62140665292c2885304c402981390e8a18046af831f0ff90c2e5a0813b00e604e41e980530e8a4b7c2ad8a3301be451426c84a70a2904ee09c8745117d04e65a081310c020f4c0298139112210a4283850106162cdc03980df0276089448f9561189251e49fc430b87a60dac1e9813b0d2a0c84232830b060646c234ac0df2ac2451409d83d30d2a2d4447b808f0fc62ce45acc52b0edd2d4609d83d326260a4423280c507a60a44237888f08aa0a042da8ca328e91a569de829108ca10d45e8801a885304e45a081310c02181408583d300a61a54193832100e628cc06f813b2ac24514214931304f223dc41a8b1d886a0e7247bc88f087611a234ac3d306d62d045d8822500e6086c1e98053054a04c406f813b1a222d0c34a84288ab715642ad886291232d04098860107a60cb43ab8c4b0f4e317c8e585590cc904e609c80c5146521065718aef0beb18cc61c45258ef6389a27cc9c912ce008c73f8d0a8853129c00d84d7180504e61e98bbd0216014c1e981390396051406f81310c0213e426284290a4a38cc2da8e650ba63684323869d15f22c3c9fa8065216a2fe2292cb4107a60cb43ab8b75008a2ec40108d10885304e40e581310c0200e44188429065a1d5c292442988522cd457144299c6a2cd456d8add050210a455344f9827204c430084f900722cd400a8ad88a4b17d428944f98c0218141e98841046a13e41968b7489f338cc2da85d30d3a3cca09cc1310c0218141e980530272131428084fb0a4a2d6427c832d16ea08d442088311126370c289484191222b844208b0a9123224456d8dcd15b922462da88910ba6438c38693469123174c8718bfd268d13e627c80391c6616d42e98f330c8e4c82292c131027213dc28084c50c0218141e9805301be04ec2fa8b1d0a4a086c02384d700361a54152832d09f200e444e8469038e10bc9a5469584f2224413145258c0a18041e9805305462ec411a832d09f22c5401c8e6517fa438a09cd59f026228cc09d80df168223dc09c80910c0218141e980530a4a1a541528513176207e44188045113a32625a0c10b07a603a40ed8e1c91ef0f4c5de8053011a04c430086050a4a1a542898891886a361a34ac525061e0cb427c8b15007238cc2da8e650baa12342e985151b42191c2c893f50fe9144e1e9805311ee0a9209cc1310c0218141e980530272037c00b8b59166e0c84289852583fa13e2289c01709ca0a9459f83010a2616ac40c855f0a29144e27c831f27ba1dca09cc05307a6144c09886050272149401c81fd008a41ec2fac05307a62d0a292c1310c0213e2022c3d300a656ac02280728273014c1e985130262180409d8b59166e04e427cc891166a3b6209cc4e50c021814029803903fa011418f947b094e189c2ac8514808b0f4c029832d0b562dd428a84a7008904c608583d300a6052c098850b018a03b40e581390a4a17d45a084f904c207f434a4b418bea1494085850b03b2014c1e9814b01da1d14acf8c3d0036315234ad2090a2e18242ab95ab00e517d6085805307a6052c06f86950a16076429285130272072c07680c50262011c26c848909f209840fe8627191e4822292cb410d2a014c1e9810b029603b409885f504c207f45a8832700e6169429293e10a352d465a0810b00a60f4c0a580ed04c207f406f8131054a2ec40fc8045044a135c9718072968304c4029874509b614642d28073117f08941938bb08beb04e4085850b0396014c1e9814b01da031427cc4f911222cd456c85f50029) (ReplayFast.packedGroup 6 0x2d6e23192c31bfa118c961801b0032005c75c91cd225a006400d80171d7247348198c9712a6118c96183f32a1a14e429682b70036006400b8b5b09ca54c25adc33722de397c49f8929006e2754aa6929d10aa1de4203876f200e1ec45ad4d4ba58a48f264bc4632586006c00c80170082004430786731796104c75c91cd1d3a25540d491c107a60fd48d28177032605125dbceef14121a924bbc63727bd118e00c801b002e0104008807d007225dc77291cd08c61c246a583db065a0a941e98d9288c7118c38e48a58036006400b833f179a2552231c4631a9e55ec008807d12ee473401c8ee51b26004401c8ee50036006400b80410a160f4c0a28601018a3bdc4ea44639a9e55ec008807d12ee473401c8ee504ca1404a5e801b0032005c49f8041125200dc6cd91c1008a0f4c8198995074a2edc062835f06ba080416884e5053a00541b38b9f08b6118c268810516f222244528c96976f006c00c80171a9e55ec0229033132a076c008807d12ee473428094bd127e24a401b8d9712ce378c5db89d50eae09041cc80229b37473401c81a91dc9365e008807d12ee473401c8ee50ea22edc6c9c1a923812ede373801100fa25dc8e680391dca1404a5e801b0032005c49f8929006e144c0ed8de3065a27540118633176d353e01c8d691dc9352e28094bd0e261c72687cb9f0e2616f463484cd1a961a146874cfd8e7e33f238ec82f012914064148019002e006c38e8023258620ac04a87b30a012ffe21b839c8e3b0214414807d0036006400b80411782548c41691cd10561c743a987472af6259c04a8709047e2ffa38ec07d0036006400b80411782353c81983cb105602549618d932af61c741958d9704c2484476384e51c2d365eabd927b1dc9364e03e801b0032005c0208bc11a9e40cc1e5889b10964b0c415882d239a55fc2ff91c104c22d046d5471d80fa006c00c801700822f0444d882b012a548c41691cd0e3a133411f8bfd0dea44343d88e5897831d545e04d4fa586353c9ca8ee51b261a0cabd80190036005c4ea8ccd105602526c9cd4f272a3b9400c801b002e2754abf8f6d2381353ea9180190036005c0238041105602546a7957b0ea617fc28b88a7091a366c4b34d4f905a473444d84cd2a3647041eb8603109655143a3910c98571d1c6154d39a97a4b0c4378413091a006400d8017008e24fc494803700fa34e43838095106a13346348ddd016a303475c84ef0b8206bca91804b11c134e6ac786d513c934be39b87069917022c0438089106602547fc919e8c2b1a8c3528ff3164e167c47289071e22147c30a4bef80da0adc8d8476586e620dc433801700360064023807d106a13943838699874a12943848679066e005c00c801b127e24a401b886b180e1a64273873d0e8a008ca9187b904222c9c1af8e45201e3d544138f7722921b3c2df877d09411a661d28085066e19e44358c07094a005c00c801b006e55ec34c82650e7e322c01189c90f72168475894fd0d523b940d48a088d3320dc35c801b0032005ca9187650d320bdc4e44bd39042006c00b8019074a0dcc4338837106a1ec4023807d0e0e129419b8c07006e44343998737004655ec3dc85a10cf23ac43548b611411085601c92c308260fcc15b8bef00e614b410a8bd30c4d2fbe2098bee9a430fd40bb91a500de064c612853706de53cc3c7876e92b332943d886791a2a47346ec8867002e006400d893f125200dc023807d106e20d4373870723a2275483f91c116c204041d58ddb104a16fc2e083850aee2c9c45a88a9127608dc26a895919161ce48864d158036006400b8dfd29b9322e39280190036005c4ac896f1a2a348449f8929006e3764645864b0c9a2c9c03f8b4b12d21e1c42982d1059a2e4494b4d158f76552c68a4d218f7a45ec68ac0951a2a0f6a645cdd90032006c00b895912de24fc49480371a16214442a8eef07b60b543c28d15012a552c59391cf010a2d2c33686731cbe42444a9903312aa5094a98496f8e4a005c00c801b13aa553424e88550ba217640628f7504020d64819955106e11a66abd801b0032005c34c8c8b13a91a66abd88670d3225ba68ac867002e006c00c804700fa1a6465287b10e0e1cf439f957b2a46505c4b7cca517ca0bd433c884d002e006400d893f125200dc74e8dd912aa021468a82c321f61e1c107903310a6214483f82cd12fa25ba68acf411b1e422c8038ff51b65344600b8019003624fc494803713aa55344378dd9083e363c94e88551dde4bf2443c887054d343e0828b790dea1bcc3db8f829a032b943238b0e99f7034c2e94cf381de4752675c55d06de4eec2f08664997f0ecca608a589953031407685d315c9329e44d860307ae55fc415884b00622b5c581874714e61334aa28afa994700e4511c831152913ee5118039147502b62db914b10a2174416a818b0a9631dc459806111b624cc4af8ca3015a03641a884fb104d02b600580ad24ad328e2db85d10a9612743c44c99801602ac30d90dd0ae2147a647c6790cde321e5508039152931f654c8d75154131d63098617208623da638c637158931567608b0e817b0dac05e92b0989352ac54f496f8c62295c31b8a4d297e2dac4b74c358d063cca601cebb00722d025fac3f907e606fc7d64bd19f562a8a5c0d1370baa2d4656a849d15f12d062da8df4966f)) (q (ReplayFast.packedGroup 6 0x25545f794fd0eca3b942de8bd3104d085640985d082af021400c801b002e055c4e48299258608545df82f707b5085600c801b002e055c4e4823d12aa0a6496186e705ee008c3f187b3042a3584772423d8082005c00d801902ae27248a2861a82af0a6496180412a461404a5e801b0032005c0ab89550d423cac68a89cc82af0a649618be50032006c00b815713aa1404a5e80412a460a64961893f1252004403e8413047a21ac3df84cb139a537496890332382535406a8937197a16d44d694691e65132e14c92c3047a21ac3df80190036005c0ab89d5127e24a465e837b020508f600c801b002e1404a5e80412a460a64961893f125200dc434823d13ca06cc1f1801b0032005c49f80370846249c345807e847b1404a5e80412a461c6c14c92c3210a104c26588d30032006c00b815713aa24a401b801100fa541411e841f0de2273441086b329ba4b444569033238253540678b5720ea1754327804b0945132e00c801b002e055c4ea8501297a0104a91871b05324b0c49f8929006e004403e84cb20660ebc93286a107c613bc42b886b0366229411e841f05d21bc44e6827110424b4410691c11182193c63248a592463544211823f0d31215e14c92c30032006c00b815713aa13bc49f80370f7a1efc4348d51035e32f2350d0330082548c00d8019002e1856019895489970a6496180190036005c49f803709960a6496180412a461404a5e871b0036006400b893f006e104ca6e91cd047e107c21086991aa113be14c92c30036006400b893f006e132e436886f17d21efc33f8d5082af1404a5e80412a461c6c14c92c30036006400b893f125200dc0ab83a9047e1a642658823066e0d0c1a08ce120661efc83f91c10c2a22b46a8842101fa0e1a265c501297a0104a9182992586055c1d484cb0036006400b893f125200dc41393c9083e13ba34ccc0d0f7a15d437a44efa2de535c7e78d5082af132c28094bd0082548c38d829925861b9c00d8019002e24fc4948037002201f44e686151f9e1a6421592d129ba4704819924d0d42209c356910d191655ec93d84cd0096254c27781571e751a86411833b067a22b45068d510f7e1bc234cc01b002e00644e682992586345400d801700322554020861baa460a6451a461589960a6496184d11c0d132e2e085bf0a020a6496186e70c2a33a4606886f07b620d42098501297a0104a91882105324b0c00d8019002e24fc49494dd206616f4265803312a655ec4aa95251e91185628094bd0082548c38d82992586006c00c8017127e24a434688211f9e17bca2d44cb8e3613346ee86f3035e283214cc0391dca16f400d8019002e1404a5e84cb12ce1ab430a8c73104e219c0209523125200dc30d901f17ce2624356871b075208fc6708343068226c45fe857708e60a643e1461b8036006400b8501297a132c4b386ad00723b9430a8c73104e0104a9189610e3624fc49480370402081430d89d52b6a021400d801700322654819803924aa229230dc63d226e52442e884970d9226f442b46158036006400b84cb12ce0104a918615206633d43bc885f111e021230ac01b0032005c30d44cb8036006400b84cb1392185430dd1450109185600c801b002e18544ea80391dca16dc02086330ba2123426589c90f2e15c4371853700e208b22b8c7971fc1132e28094bd0082548c00c801b002e18544ea80391dca16dc49f8929006e004403e863d226e452c42885d103160b542a58b4b099625544e888310d32473411f8ed507ca4bc430d85710c2d132e00c801b002e18544ea80391dca1404a5e80412a461c6c8a59137031618f442882d5125224fc2db85d10a9623144ae8c77127a238c46088d30d720f8cada8de908ea128c3c484cb0a3d185601c8ee510ce0104a918501297a006c00c8017127e24a401b86a118e62d6c1f195b512de021444980231cfe00541b385bd173e2794083866f09a21edc30a4b5b8036006400b89890036005c00c89550a0252f401c8ee50082548c49f8929006e289e1d4823f1daa105420b833f173e536473a496f8a0252f401c8ee50082548c38d801b0032005c49f8929006e56d41d4823f12de008c2de89e50f621edc513841327920e1c4118341068646ec1be49e5847e0ea438d86f110460e141c081af0d661bd48428d550202041450a8b47214e41d24b7c0390082006c00c80170f1e1f244f2877127ee1dbc37185370a9e08b497284311a411a8693480848d330e7c1d48bff1399118e2de86831dce34fc2fb4041810a118c96186790036006400b80411cda259c34c850108c64b0c8a28c7316b647341e3886f1a22104c76381dd08d2309444e469980820114abd8017003600648a28c730a0252f4736907f12de259a020c501297a006c00c8017206601041d28b5b1399010623192c320661a84652850108c64b0c5ad91cd066e301c00d80170032325c613895512a6457c023893f008224a401b807d16ce104c34c83db065a33f4625809502ae31cc3de82a11cbe36cc100835b080e476463b46998f62118c9618501297a006400d8017008e01f43d980950e0e0fcc39c84e5056e1a644b346a196b61a848e64b5b88c64b0c00d8019002e37f475c46a18032006c00b8b5b1392118c9618019002e006c6a78c9712a61a8420c895507e6352ca2f83f49a9f104c350c4630d41) (q (ReplayFast.packedGroup 6 0x184c0a8851d0a7a4f1c5e98b551aba2af4083849d1a41344668888711f5d344668a8d1110e24e543318631105634e47068ab7175244bc6668af29a73345468888712242291a690c82721ba11e40ad88e711a622b487b84a29a2b21c455c4d11905221c4563939510e219cc55d4871a72a198c73888970ac24a8c209843110e233f65788ed710dd21c69ca8663112e39c42b092a308623b5c438811b272a18c4331801b112e39c42b092a3082610c443793d7151521c69ca8663112e20ac73885612546104c21883d50cca0664237832d19fa34445298a590f6619cc4384d1185024e543318897105639c42b092a3082610c467e8e0d1dae33344378ad699fb2ba45e58b0299ef19641304c9787ea4a9c0ca8072813f027c73888971e421e749514c8b81ca021a637c26115ba31bc318809f25e9320e19b8f9e98e719fca694b6ba4722dac0434c67aafa2c025ffc62103b92f4e15f83f896b71efc20d886c946b1acc7a64a11896e36124ead11913a31b7c36e822b097201ca4e6c527002d2726170822e92eb380c584495592aa2b9a4b7c851161d259e3398ad689bb2bec3398ae68913471c4d34335878e4e7c06f89c9139a4e7c0628089008a25744b39119066a1de42448bdf05c24fa441786ff10561ddc4b786b727fa0af426e496f840225d45a0896f13a20a02078c0f10d4525be5a0897512de274450f89e3133e2b7c56c90cd154d27462ea913713a127369cf80df011201144ae896722320cd41e389cd06d127466e38ae6939b0b8410d87af010e155424549c986d2086c04349c3885e0fca4dec7db0fbb1f7400b4995a1de0c0c4c4c42f002d25d65858ad515f22b8cac88fba92df2bc4572847d2279259e037806d01d24bbc3d7495da7062572148c29108dd25761e38967078e0dac4ae8089256621824b3c36b01c62ce24aec85b111e02241e3883306d60da406280f305c2086c4ae862d0c52155474c85851d5201cc29a8017142242324aecb411dae4dcc437841307ea39e479a84190ba618cc54a495995360eac52949558e3e2baa494c73f065a0a7a044c3c706d60da4073821b1252021e04380889253022c2af83c7222a15543fe85611252178a4a9c1011ab924a6415860c81170f1c76392dc8113022c0448016903b1a0c74e44ff90a2487a27bc4ff0ef21e445948b0f09ee2ad48ba8851158e2a2c68083c71d8d13de27f84f7158e1cfc3e3832d103a16443c88b0f16521de47138af102d624a43b592f8927f104ca564929961e389c57889290c6218b2494cb0f1c4e2bc4923862e89ff13dc39f87c723ee2b1a27bccf710662c34587889f09fe1de43c78b290f2a24a45878e2715e213dc2becd0110a113de39f832d0a9e20cc5509211231229641d581010afa12a449f939f0bce2a2c27b8991046a33f249fc0ef01ca2a2ca5689c322ea104c70a8ab48afb405c54594ad22ea104c2be492982f62bec5868ad70e4a389c5788923242224a4246946292532a8451d89ff13761b2c369882110461ac4357820110a621440f98bdf05a2192c9b5887e924711f498a44ff89fe08d419687c70e7e20642a7883315422c343b7857b2076042c52c83ab02020e1c1c2836708260cfc578857daa1a2ad227fc32d0f8e1cfc40c854f19fa15f42d6877109fe13d497482a11fba0f1c4ec454f8f8e1e4c40c854f0edd229604682c1085e11aa44ac18f2141221e3aa8603105a015c44382a490af1de43bd8e71161d2126570863d15d9211e3e987d1002d1f8e56d871f15bd1d9616b83308e3b40a431386b709ca45dc2af950a8d433a742f88f1a84b707e412d468b841600244bf835b03163c5230dcdd310c518565638039157513be4548eed08e61752265d21118cd0f6e43582f510dd0b6e3a88c08847b2b445298e0d14d9055e2af85e2808f0244229401b8036011a0a9c5e30bce157c3334085856e374a023c861010a011c04ac657272902164308ba9003a38f40369182808f217c43085611752468416d8dd300e6054c0cd81fb22d100de2db85d28037225c00d80371575010693083f28037225c4458ac7112a2b0400d865710c601044ba8b388083195c431907301de2ce201bc89711162b1c339889711162b1c44a8fd110d5006e9ca8ab9157618cc33985b71e5e2adc35185910ba2174c24680c506d6478c42388490a35005e00b92c302ae1c7200bcca502ae025402095230a0252f426583af047a31cc00c801b002e011c49f8929006e01f43d8870710661c248e684a5066e301c277808522c243ec1088e0106be2d2c63b88c1201e2c9c46c91410aee3ddc6ed80da810b010426583490f62055c04a80190036005c02383db0a0252f403e8833239a13bc437841307e627a4a9183af066e301c3838709010a219c8868bd31a5e4654413957b13aa16f469c89530dc61e64a8644ef8a0252f40209523075e0cdc60384a50036006400b893f125200dc434857919062c9c08285f1104e3d545e944cb97ca006400d80172066104ca6e91cd083e021428094bd047a256463943db8082548c00d8019002e25545f284130066106481994dd139908f602095230036006400b8085228a40cc30a823d10ce21b443584130cda332ca7e8ed685330d7c1ad818b05aa01aa11ec7b100821404a5e80170036006404291452066219c0ab80951066473419b8f0f09ca) (ReplayFast.packedGroup 6 0x41fc54283a5066e129448e492583b6478248ec131160a2a1408d8a2f13e60f6c492944106be0b444968411123224746d988f31fc524b60c3818f0d4924961ed900f124a0634669492581b6235446c8db311de3f8a451c2fb263a2c245688131160a046c51789f3135e363c6ec83db1e82401c83f8a85074a0cdc203892d10a50bee1198ad1023628bc4d7803915d616f43379269160e18dc40282fb1c4e215430b8bf70d4a0b5478888e3211520164198a9a85f718dc33785bd1b1e21540f98f430d4a100c780423395a24c5c0988b0515fa046c51789f3135e35a4575803916124c7438c8c69129e17f441085c1181a1bcc5f283db16f206bc4704131905220ac119826115d62b7c0988ad115fa2c2411ec4cd186908ce560882b15fa04c456882331ad22baa119c2fb0c0608cc11e84b1097220a44028b09114601cc88c91312b52089c16c808724524fc2451c0eb0cb2179a119d27705f604c4568882b15fa2494575932715ea228c119492590562bf409887039ad22b4217dc1311cca0164381882d0c060bec062892485f73994416813100b21c0c30182fb124b38ec49242fb81d620b44028e6505f62a6c5368a8522321b8c1008b949ccb180c2f18b7b05f61d3c99192b50db9398601c8aea99b3016439449b581da336217dcac1047b49dc583882b15fa2bd4356813115a21c3c301882d18662a6c3d881590e06178c2f4823d01da46fc542423d8c6216f457592112aaa008c6828fa482b340a40ac4233818239f48d941599cfa46cc3b74131a06e2b040988aeb105609848c483d7114e2bd41e88a8515fa1ab42e3860509ce046c51789f3135e0dcc19b88271a2629b411e8759112e2c1c72f85bf0b8243ec73081592ada23020acc053150a046c4f989af11b222b406d81e506c208cc17d93f9136a09e40ac4e618402082c5d888ad064e532c4604d13866e1ab41d087111ea10f461eb911482632b041eb882b15fa20b454d8131066e0f446898d8d15e90f465608897160e0f4457a874d114e39821e8c82b15fa1ab44168a9b02620cdc7914131950a04c43a683d1114e2c1c730cc3f15bd04c656083d70c0a20a45848683105a2a6c4158afd150a04c474e933d23fa183c87894f3276e0fe44e181769cb301e403d87c09c9f10c42344e4395be2bac5838637145e27cc4d780ad166938ee1eb8ac09c733db456f4e2981da44d23a0c75507aa00c444d832d0bfe221c04887409c2f3c3c9e19407154a35dc554469186221a447ce4e0d8f76465a3f0d33714b11f7e3ef87e1002d381e0b183fa9117222c5724e0394ce16dc5324e01904216f45658a67152a41945744dfb8b7a2a526fac5bd15e137b698c8ad69bd73cd457240c38186021a6f3c4c50a11346e21d846a82232ad419c8a8a8087044402147d98fb22b92637cc6f14a133ae3418ae898270dbc1fc80bf032601024e5c749293110de8fe87a6821b3b740868a5f10623c3a086cedf1dba10ac1f98edd10660af415f8edf1dba10ac086839f14ce09741ce883101ee3574539410d94b60ec451f8edf1dba0e7c01c8f0f14be10ac21b801d021a304c1ce830119d510de01c8edd1dbe296c7878a5f085610dc4e5898102d62ca468d49cb9dbe296c01c8f0f14be3b7421b8de714e229cc4e58deb0caa47145324deb9dbe3b7401c8f0f1e92297a64bc561192d379e44c92e69a37385471593a8886f0e7c76e8edf14b60ec451f8437007229cc33c8a6d19d2346a21bca5b086e20c47878a5f14ce19bc53689811bca072c8d286a5184202fc318863314c6360c5324de588ca4dbc6f1c3311b9f0be41f94437886e10ac539807714bd33ae419825c85371e5c7bf829b19d523ee35288fb0d450e56430839510bd364e44b88611b2638f26e3cedb0cf200e45454c1b81d240ba1e8c74d1b620f4460d4dc3838e13926ddc0e9077a0daa675cceb10c5145e25584d90c16145a6dbc0e3010d36c63d683dc9b57314c6914da989ea4bfa6d1c58d09c9366e34a836887a30f449504d9788d211bc17e83309b270f2c8b24d85878a4b2a6a7c4f71605352e1d883a3203934fe5878d399c4e2bc2690c7cb0f9a005a60dc74d027522568dc86e286c703541d8877f06c6175460d882511290d8e06a83b112fe1b245008363031e448a3fdc70b0f6a547c3f84047811e011a3fccafb160633d453941bf915212545a541b98f1e1e443bc87b10f9a1da43e587c70ff21fec3e48017037e06e46908d3915f22c0469f8ac5037211bc2098af916022a2467a8a7107a64f4a69fc6ad153e0fe42268bc514e21c446704d398f921f1c3e687cb002e34840dc81bf0ff61fe43b487790826494c5818aa11a720e7c69f844d156a0cfc6a58bc516c629ca6a5d419156934fe3e687c90f96005c2178ac69a7311bc1fc844c9a4310d49298ac69a2b1dc42c387748aab1dc43bb85550a6d34462fb85fb0cde3a1a2cbc43d0b2d222e3198af0879f0f3c545888b15ca1d642ff907704b1222e2e393950b8e0f3c5458af10c662b1c44b8e0d27ad0f3e3ac83cf20ee20ac706882d1096296455085ff10e3300c1308ed716c1198e9ca866310e2006c4458a7896ab0fe41f981bf08a5276ea709208911720b44388ab910e22a3c9ca887115760cdc1f193950c6221c4688866311162d0476b885b00362f746598b572abe12344ed8ac721ba)))) (q (q (ReplayFast.packedGroup 6 0x273c4e292112232021c07285eb1372179a517c82b101d273e3cb8779139e2a2494e8a7c941720cc53a49cf80721e5c40781c7139e20cc4f9d3a71565273e3cb8779038e55aa407c0390f2e1e3c0e3879b22321de45178a0b13e605ec3bc880f1ab22f0c5458a89139e29da5e1c7132ad62c3c4fd8ab315c64fd485b8dd70fe2295c19c83b1200646041fe9062901f1de44078add253a2c02407c7791786203c55a8d011516100442c480f97861c4c41b889d0ef2203c5df8413189e0f4c94e93be989f1de4233830f22752f0e3898837113a1de458793f526861fcc562886d061e0f4c5cac41308cd282e41b8039113a48444f98a0b00724d0c5808b0f19d24de43368413158a2f0c9f24a0b8072282c55a8aad0f661c4c3f8886b0d362142505c03922ea2a2c54189cf939e262c5058ce90cfa42dc6394a2f8f2e1e3c0e38779145e27ce58389f3155d28be3cb81c70ef22e545174bc38c520efc72d4b9580723d9401c8b95156a50645874b95807256143d9886b166620b46474a2f950e406458549f3a2ea2a12285c0f70a151a3e1cf868f07662b04a608a5282d305a4043425b98c636dc1b5401984b600624e2c5350962132a4adce9d1cf118767998ae28ad337ac437425ba4d653a20e3c1c70c3a4e520e3c25b0ad2071c88c491d923a2c0a0e3c16b0ef20fd40e38d33124b447c6cc8016923b20cc9b548f58e5a2992470c76b19860fea30ec569223205ac3cd88e084b7096c3cb878f0ad244640b5879b160e2c2c30e8ae311c34844316911f0ed6370c1fd461d93f600e45878a89136e19b40bd861d11c22a7c1d28f1d11ea18c43228a37136e0f8c0bd8ac5123a0b44035491d95122a7c1d283371ffe0d7c062892491eb0cdc35286a309c2166483182d119062822470c16b11c11876336816b0c3a2a7c470c981158918764fd8039161e05ec19b83a523022b1452b835d1e3a031449286310d4a1a8c2708599141115a688c816b17a644640b58bc30f362dac2b4808703364e5a12dd11902d61e6c470876b0c5e1e6c4708769223205ac3cc8d9900720e6c00b861d223e16247368c4f22ca4eec12d83cb0dae1c1c41a48e1a3de550a30ec03922861e6488c950d1c82066c1b5838d008d15a65b585330c5e06540b980730a46021a28bc5b517c1038e2f093072421008e2b48a850c3a0da4100836b10462384431877900461b347844023960a008c57a8b150e4e257453640238e122c14111822917ae29b407480e30e361cc402a802315fa145c56848e18ad22a1430e836b0fff03bc91e461d8ad22a141b4820106d62134582882313e626bc30e8aaf067e0d1c1a28a9b0ffe197c6e9941501ce4cec161822b14da008c57a84710e4e22b436686cf12b640923ffcadf0ad22a141b58631018a367230ec631018a209402085d315bd01060cd8dd30cae039c16c80408ad30ce419b8aaf153610ac4c083f302a215a44478b090c3a18c43ff82d708ca072c98e86a48fff18c45a98dd315d62b7c33990dc8c3b0ce45578337153615a44478b091302054421583f3067a0cec41289f3135e218c3ce8b391e92385415e816302ce2bac04380170ce611c42b288ad128214fe30e853f0a3d15a621588610ad2217a2e4c86110be066c59c45a3904221442e486ca8ad31584234846703320b7c039450f8cde398498e44cf92ba217a17dcce50ac2217a12bc2fb0c024ccc56f84e70236095c54d81f3099e00e4575866f0c6634c400a8caf0d4a45fc2b485a3030a074c47a8948899f0bec3008adf138a095c54d8105266607cc48e80f7172a139c08d8a2f13e626bc584931d1d3a3ccc28788e1150a0cdcaaf8e650c6619145758e6707a6014c4398e691ba2133c0e581d3028a23ac47680c50ffe39142ea897f094539a651789f314125462439c41f180e21ca733c631150a2abc9998adf145e27cc4d78a6d1cce0314492923c9ccf0d7c2ea90e91d5539967998cb30d4a1a8c87481d30ad223ac49a84d491c30f241b580c501d22fdc2e9450fa63a095c54d8b0905f6180456f8131160a3ccc4e28105266607cc48e84e7023628bc4f989af09a61344596850f150a01148788a6d04021c6c4f282730f7e42a2287d31d161228bc4f989af066e557c980841f1b6628244a2902d2429095e17d860115be271407b8b9526660f042878045150a20c4584931d1bfa3ccc034825715fa238455789811c4638740e581db1c771a945fbc63124792386a3b8efc8a1f0f0417d860115be271407b8b950a1e23824e2c5cd17ee00e458448e1906623844188b091bfa0e7459c8fe691c320c45848dfd073a38540fc8369280d143e1e082fb0c022b7c0ed89c51c7623845758bf70a1e18cc07b9259195d271607491f891c305ec7328a6d06e60bec3008adf02622c1408d8a2f13e626bc5428e3b075e2bac5fb866f0c6634c44e2801519662d5c352917f009215a48748eab034609dc13982e711c139965368131160a1c6c8574e3b8072501c0b5898099a708ac09d4c358956021a5cac2fb0c02046c5ca80391c852e5617d8601160e2b7c584931d04310bf617e92ae923b04c458283a9074a29b40228a8484330f6c10c4805875227949008fcb020e208441194d71fb2301c6a842fb8262181c11982fb1009228e26284ad09150bee17d8b09184e228c1b982fb263a2c242e38131160a) (ReplayFast.packedGroup 6 0x1a349374433886610d400b44638e7a16a440a426b8b7a118c7f6800b04d53b0e63b870104261b4a760c86f07b636cc0d5906e9d77127439288210d9e31b4108821304163d9c45b8c770a9a151c2ec84f301aa013275cc73903f93aae10586ce9d4f1cfc1968e979b2a2062748c6ad104e2f9c1a788529d031b148a94c75995e17445ab9124942706bc43749d783f208b2425c0c90ba9004e4158012847b2d8c4118ce08027004c11e4807840230aa22ac6331aed004e4168aad08aa297c5468aa30026291440388a72a362a92009c013100d1be630186f888ab11541ea8aa288ab1154740889b1545115640388a7105a1d3c556884b105252e4301805708aa2a8c11a958517822aba403c829047a2ad499f882d100e2a944eb8a5f0bfe19e45468aad15563a946cf83cb1a2629da3e7c7cf0709275e2ff80311545201e55a8aad267e2aac38786ad18661ec433c84cd105a2a3411e8ea50e823f2c52f423dab0209845548829156a08f45538a4506e618cc33985b71326284c4eb813329122acc6c78c6518e908f61308829154e2ab45518aa9156a201c11e8aa4900f55fc99e4013955a20dc74087472afe1be44148aa50c06004c76b88069cd339a45594e81955e2ab441495849cff35a455246eb90461bac1c24e7b841635e487b4c45988a159a73bc57905d636ca390c7210efe083c7dd4e69932616dc31985d310aa062c2e888510a96284c16a8c77127a238c30984750b6e185c3098c9902b601ec28f4e678ca233ea730c64f29f232ca720cf4b2a962d3270bc525155d37fe85681d29bc719fc91a40ad815a44da6c1c33d019e0d7a6bcc821104a3dda0dfcf550d9a1b2c10581be9ab32a5c38f8a9a82c3010c0b080c29a6f179c7f480e09a67168458344418e1a110267bd5012a7d319e3859558989f54547994b358b8e2cd261ac82329ad1fee35687fa96f31f34a1b4a3780723f324fdc03928e51fb63238858873356fcad741798f8e3aca073c70b0731021e073808682cf059c043416182c2021a0b6c16d010d037606e808681c3038404340df81be021a0b9c173010d02fe05f8086814f029c043401f803e05e20bbc01f02ed045600f8114803b00740bb4113803a044a08cc01d023118ee533863d14c917b652b8a7124322b520bac5b70c7505be3cb803d170e1e3c0b78a5715de16f44e28b611aa505be3cb878f160e280c5858b01007a2bbc88c8b87186a313c0ed816f0b7a2c0451b89b7002a2e7c1b38db909a203dc5bc817482df28dc4fd89b715c6141c0b741758e2628dc4fd89b701d6180425b8175235205242f68a7100920e7c31889e504ea1fb43514c4f8f2e2b1261ac797153e1e5c3c7803d10622712591c05316452f0e3428b8d820e32f25c3c66f15dd28be5788aeb15d22b2c3d98d3694071e3c3cb803d105227143bc8e2713e72bac5c68af0910706a452345018e9e220a098c13114a50f66062913685fb20b4414879705fa00f43bc8d3f10de00f476b42fd940620a43cb803d13e61e6c88c87990f1e104c1ec82fd178628bc70a8de31e722e1c9bd84850a0230d441e84648a0316cc28387790322075c1fb82bd0ed214042c7866d10a2563261ac79b0f1e38542358f390662461417c937b0eed2f0e17e83d90826280c41489f3007a1e6c88c87970f1e28bc6f18dff296928be2838e1685fb1d34209882913e600f43c78a2f05fa4f0a517d1191c2a0fd479c816718690f66453878f105227cc01e87970ef20f645178b0716024fd46428ad4945f28bc5e1813126a52f0e4288637171b34245744a2f98aa2142501c8291405287e55d85b71571285e4108ce0941f31a45654a07aa1e4e442fc8c69020229224f9c82913e507fe11181fe93e727cc501c03d0f1e2b1c55d868328f927ce3cb803d22321e3c3bc89650a0e3b5c4288c6693a719cc53349cf8ce629324e2cb07161e2c046ba8aee90874bd456e42fd9dae04ca072c46f05fa11a201ed11901ca00f44e2826119ee405c07786db0bce210c1b649c5905600f601e88330f2e00e43c7942f01ca44643bc88510c622714679930a938b1e3c88c80e5007a1de401c879710a222741dc868f0c422f94407c41308d100f601e8039106900f64078039038e00f45868ab1184e2a7201ec779007a2144347c03901ca44643cb86311a02405c07786db171a179a01ec0e5038e1e6c88c8779007a4a74553921119e500f6072878f0f361e644e289cf07560ea434780e50f1e106485b8e9d17d2274c4f98c73007600f46bc49f3942e280c19a8a0693a7265c4c18335130d27163c789c5139f2a6c50789d3131e45ec85b8dd729a527163bc87970f1e214431880e522320cfc20c8e9d16663c6c5f48c07007633cc6d0929d133e287c639480f80721e5c0e389f28927534458740e580721e5c0e3880f106628bc4f9880f139e1e6c0e38833242200e43c7911902f61de4072811b01d6360c4e28265178645d42498a8a9787264c5098aaf15622ad453b8aa50e5619e4652885319be1eec203864b2b49271678793c3155e275c5528679194a30843dc87bb215a2822072c039101e071c419878f223205ec3bc80e527863c3c9f889931426275c53b8a8d10a6101c4288dd922f6493c3258b4c81cb1e6c4e79211101e071c3cc87972392039410e82510dc207fc25b876b0c1a5252072c79b038e)) (q (ReplayFast.packedGroup 6 0x324487489ad0ad61a6c6d983110fed0396563800f161e2c243bd8a8b0e2e139c2e38b0d0e3e28ec4dd80e504220a4453947178812193442c4291937628ec38f877b0b8e139c072821304ca45d455a8e2715e227fc14886cb0d1e21641ac83550e2e150c7ca88130fee19ec73b82eb1e311c5e100826509ce171c51d89bb13fe230416588bb11a6014425090e90cda19ec34f953120c604ac193908114b23f8c5d8468f8c96230416588d30d3654ca148c20b04261dec51d89bb13fe208441186ad0d5e342c4298b030c960d544198aa103e621fa072c6cd0da6214442986af0c9a192c2038900801f2c2457d868f052203943bc8c09200a35ac0078b028d2347cc116400f98aa2bc458789bb1dae37d46c786170f061e0405986b30d6a3fb400740e585222bec587868f16121e0c3c08779147626ec4ff8ae51a02039438b87ef0e6e40145818af10fb23f5c89b86750ba2062c4608b4b11a6148434847ef8ef20a4a38bc70905271b74246931481cb2c243478ae51a022c3c14887830f021de451d89bb0d461a943f787e903960a4c54580e514b250b446088d3262a1a462738afb091a54b44f7847908e61bbc58140e5958e1a3c587829115f61de444e804507924c5424680e50dc50a4e57289bb1476139c149926520950a4e06a85d324ca1c5a148cb0d15ae2c242d0872b158e22743478b0f052212342798afb0f061e043bc8a3b13760a4c4278cdf0d5619b40d38187116623c40e9804b024629cc2ec8ae5096212e476b84f19b2644c2149c68f161e2bec3bc8fd722620a4c680885485270804587868f16122c3456b8fd715f62b1c44e82912b1e1684395848d09e61e0c3c08779147626ec25884b909e22964149907f11722a2c72f8b4a89e308040258a7321fe089c10e8a8b00e60ec45cb919d02d22ad44c08aa085272b1c5868a59009a099483f8a8b278646747a48aa085232c3456b85a10e562bec58787830f021de451d89bb052218c44278c551a02191c32688c10dba1b8c2f588d303fa3ae41008e63106629cc550804b233a29640768a8a85232c3456b85a10e562bec5878a3b1376337c35581cb034e21540c388c11166234c47881d305262b943958a3b137627fc36e86e304020a44539804b12fa13c42ba869085272bec4dd85c71cc61b74371804b14e60a4614982908d1f2c3c69c8afb0d1e00f480c8b0d161228ec4ff88f915ae1cac2d08cdf0fee1b740fe8eb90dce29cc7d7856b0d560c440d3893091f3401436e468f9a022bec62a88f915ae40143478c08a0231adc272862691f32bec62a889d158e2c34584872b1f5e1ec4808868f11f140465848b0d15f618c43478e2b2021406644e8ac7161a2c244b78c551a0212c425c84b715ae1cac7d787b120231cac650830f0c621a3c898877122ee07ec16c899500e6469c0b486290cda30840e5819ca00b1cdc0fe4fff807a44c27f9c4d510ba12827f5c6b123b53f8e3a28b029fc322cc46088e9115a11d46f4406b84221cb41d7806b1e820b348a09116801f1a8c2cc800f0c253f5e62a8855161d3f460c3818b025535166a28ab49d1700847d84d93843a089c0398169298921c63e6877105624bea42bc6ad1d151fe63398aea8f9f0d946db91190dbd1d3625a851a88db028c048848685fb3e3c3cb91b90dba121c25a84ab0122028c7d8406780ce0bf483b8ba885fb11b403388a7272a11b403388a715ca1d3417e86dd1a0212343ec85d085fb019c41582fc87a312dc7ee4067958e019c1e89277161d0f4623683d11516019c2ff8259161220ac5818a730dfa2bea12cc75311360962033c82b15f60f44545846d00ce2c3c5639489161220ac1e88a8b15f6215c3fc406784c22bc42928b0915ca098456387d92afe019c52c43d190562b1c2368afb0f9e364c587957f16121dec94e83d115c91f3e1e58afb160629cc2368a3b137629644168aa1074e040411f88710bfe367c58480e70f9d329e2928af088db29cc6538a5908da2b5a66cd277158d329e4168aa11f9a33646538ac69c7f1be45634cd9958e20b45508fcd19b22a2c53983a124ee2c3c56b8b090b421cbc19b860310562c0c98f82fd099a38fc2f48b6f0dc53f3656b882b1f972c0c1308d6915e13ef6787801288db20ac581882d154211b441090649f631dc43ba85870a6d10f61f9843f087a005a7d7cc85161103fe07f80fb16553eb60489368846308c45504fab8e5e0c4c3c18ca09f5304c457581a9153531c66388aba9f4316f46344f9f87720dac9fe85350a5a4cec0434f8da7ea2c027c1c7c70ee1353e6db80c296db1ae441b8ebf0e1a353a492c92502e22db27bbc407211243f27b7c83304653da6072836885971fc43fb82cb05d62d227b2c66f0cf218527abc039158d3d4606d800929b53d362f0886319e62f5a2f0cdd3045617841b74f4789621b8a2f0cdd3045619845eb85e10dc53d063bf8b3c8b2719c431a85930d450a8611382a09e7f190c46045218f6e1482342c5bd0d0a03fc2fc4f3d8c7a02b2714c3cd1c513cee326885485e71bcc17986ee9e6b0ef488a4f25846a2f02790c5ff1b3d3c5641686f90eaa3362782c0e1029502ce337863710aa0b542de85f9125a1a9482688270c2e068c0598c7707ce4b4a72ec6431cb93bfe2c485830c4d3b6e045939f033619aa769c21b12513b264238818886b) (q (ReplayFast.packedGroup 6 0x3b6c6a2893f2a190c7635187f10fee19ec3db8e771e31081e9ca882b0072019c10385ff052700c456342078072038c57d8b030d5a019c90883290eaa2b5c38782071c7e015c1528235193d081e881806681c7081c41680e3052600e41038631001e00e4587831d1a6a351218ec0390b75038e01c8293001e0c74103863101c62b9422185bba6b6544c9618495887e277a221d3c3158e0ee41b580c50e39038e01c803d063a484422180e32785110e18e803905261a7c007431d80720a4c18e87350e66003a149c207092a20cc18e420780720a4c18e8207092a2c3a18ec03903fa16ec03340e38456038c3724207840e0a4c18e87a504c2110c90847a5807213b6426800e8887089c7ff431d80722134033800e840f00e41498b031542110c31889ff0fca0c745868207151651449088ae5007a30dc89886dd14e60804246871b047e09c48c985d11a06208441289b10de21bcc9e483850aee06bc04d431d8072019c14e8260840f0d2401c820715ca0a7434f93c2840f00e47ab8aa1066e0a4c58186b90c6226ec4ff860f09f6171c7cc8b57156a499401e935b2a26005c0cf842f263619b430f86a30d4a4dcc3ba8c03262a45fc08d82a909a631a479990e91df23c0459684e9040e07da149c03905262b1a14ed2110cb20c72149c29d09da20ac14944ed89da3e4a149c039161e003c3999451242200f4149471d961e331c2ec43c3805e005a14ec0390786019c14e800f27862d4c32e84ed17ae3e8c51b429d878600e414e93c28d3f484432c93230f4a2e2425895a905b219c60b983f8878700e439c83c30cae484432c882b0ce10f0e01c873907864e540079395007213da2ddc74f03f9110e01e803908862a2c34e9131044e2d4c9089395161a3ae42dd86dc8d3b019c53983af1619110e34e803908862c34a5c80668887066c01c88370d3e08ac5a980730ac2157400784430db91a7e1cf83688d3b0e7c1b5468f95420ea453945bbab1e20dc01c83af14e616ec57292110cb219c61138b89001d16ee24686311965150e607836e89db563c24acb530f5a56a401c83c31b6228dc9e144438e6607f21a8c3511b390a76a89935b002e0a4621789de84cf1cfc0fe41ad8b3219c4351403595ca2c34584871f001e2b1c31886450c9206b4431877901ca1ab43578b0312ba48f43cf879d14e647f465f8833006a01ec2e786d2806b2a8452c93730d3a00d20d6cae50c9219145868b09147626ec4ff8a8b04ce0a440d688230d5a247474042918e3e3b0c2ea88211d563d9a133ca8b15ca19243228b0d16121c7c51d89bb13fe033c2e78ec3228206b6545800f01ca300c4dd8b090efe28ec572877913fe38dc87b8c74834f156c07d8cf682bf32a41b5412b943208fc1c28387067e3862072cb0d16121c7c0078ac7167a1b2c10080e502f604ac2d0859902be069c54590f114b2074435281ad1dae073632b923c835b2b1c8788a5915ca034c60185d2834f3c4c1a48ad7091a2b940d3860f00ba28ec4ff8ed7002a43a43528ff3094207348408f44834f2bc432b954908861804336940f14b1057e0bd8bf6825705ec5868b0917ee1c7c3f887f705d6016c59e8201147626ec4ff86ab0d4607440e6856b14b201fc5938911062a45241028a8b07920dc40768ca91dda2b92072cb09161a1c7c59e82010d962b1c51d89bb13fe039402f8549092a150c7ca88130d561fdc2b581a705d628246a8807f12220c548a482050766099c54588ad26622a841a180f981f20e12072cb0d16121c7c3658b3d0402003c5638a3b137627fc07282110416084c53982cb18ee23042d088bb00a204ac5728a1d1ece2682095c5a115ae26ec51d88c111a6123438f85c7094211cc0af80c5025629640d68601064e374c2f141ad87a6014c5d8829d0e8a08d45fe8b0282570ec4095415fa2ba0054578412b82561a7c87440e596122c3438f8b3d04021b2c0078ac7151603949988aa102be11dc239907f191229620afc20126622a842e3871f147626ec4ff815f073e0f1c1e48a7314b2083c4d488c1068603e446983850942099c650415f84024cc455085c70e3e28ec4dd89ff06e20314076815f14b2230446984a10b420b2c4d480f92431057e10082c3041e374c53983c70ffe0dc2072ca8b158e2c245868b3d04020394107815e81cb1c7c3658ae5092e2a2c59e8201147626ec4ff88c101ca209c2dd89a902bf2f7c53940e5937627fc516836907722a8203dc201147627fc0628371078e0f2453992c114b1003e5848b0f001e1dec03d8d0112dd01ee584800f161e1dec586871f147626ec4ff80e515ae16847d7815f15161c5c03d92eb2292324c165407b8e3e1dec65082eb0d5a342c6a0864b18ee22cc5a48939228223c410887c5140201ec2b581d31841057e5878b09001e1dec586871f01ca057c27686ca82bf03945878b09001e1dec7138af10d721ab46858b030c621c749ec40e5961e2c24007877b1c4e171c586871f147626ec4ff84e701ca0d24148882110461ac435686af1a16214c318864d0c96483452c868f0da634ac246892b126617ac471914100c2031407d8403017617e40d6815e8d1f0b44a2b8c77135224d407d92cf0bf50a46273877b0b8e1c7c51d89bb13fe4bac365848d1642296468588530c62193432582d10bd631dc460868f018a234c1d982050942) (ReplayFast.packedGroup 6 0xec41d68ae115da29bc1338ffb181218321f5c6b9031a1534014906083eb0ce4200836110aa06348ba854d005236d412c809d013207d42e580af0b76036c1d883a313ee2c3457b8a9d21f620cc57f869f07d63f3c793469f916623a431881510c220574576819f0c52447c27245bb880221548ba854d04b2026419c88d511b6238c45990fb0592411c57d83ed083a18440ae41f5867210041b08855031a45d42a680291b6a027404c882703ea0ec406389f715ee4504ab341f58672209c8ba840106c221540c6854d005236d40c18259013a02641a485bb15ee27ac57d906127aa0b24823883307da2bcc05586b50d6622bc45888e911b6242c0fa914b01b516ee2008855031a45d42a6802901320ce487d90f71166231447488db12163d4480d863d0e390bb60c184011b6a027458283b114a60e9454d833906c2213442a8631018a36842f386011edd060e12c809d0132100419c917510aa35042a687c50b8e060c32182ed1b6a0d840148b4b1166231446d890b1ea20ec44fb8b0d22f641145e542ed8306100412c8d4110aa45d42a680990c8600ac462890b05da184447e83390692209c51085ba830709641a48a210d3e1f648ba877b080221546a081828d3f0f8c1a4809d04b245d43bc877b0802215431887c50b8e15346a08099067226cc5768af726fa0b6c75c86df0d3e08047fd8361031a22cc46288db12161b947a847c5813202743ff89b304b22b8411c88d111c6499458687c5080221548ba833900661fbc1b085cb019e1c7441381f507d51ffe3e2825922ea1dec6a0840110aa1f643ff8ae50066060e3f78183209e0bb40f48fef12111fbe01591750ef6100442a854d1a82026419c88b3118a030447488fd1216209c10b82ed01721fba3ffc7d9005645d43bd840110aa15346a080990672499411c88c511c6234447e82ed0e3a0d741d7821700121fbe0f4946c8e3b4994200885522ea0ce42e580cf104e05740d5871c8fb3100412c885522ea15346a0809906720d246da8361076200a40c688b3118a230447488db12163d442e580cf104e1c740fa89ff26d620cc8c78b0283eb106c20e81f510f91c766c48c230e3a07d23e2c401013a096442a91750a9a350404c83390c1e452c321884915ca267c4f188b3118a230446d890b006614146da836107623d42282c40110aa190c8ba854d01320ce428287c4858b0b146c442ed88020ce41f5904f05da0b123e2c0c1104d1e964fb89b316551cd63a5832d077e0a9a397c0c50b8e49e405784b70bce036c372c11b0c19096601c90151cbe027420088551da20964746884d0a0e1cbc37289a3080221548ba854d0ef2026419c8b9706ba49f416980af097212c463b8fb111c651aa397c2590072100442a8e8d202a397c4d1809d1da2213428385c722ea153404c8339104e1b945cb835d24fa3ddc060848d096e231446090611596242c46c872f0b423e747a846e5874a328a282c6111eba07a4827425980721004426825910aa14144498c708a0b00e412c809d202a2bb48ba87c90802215471a86310ef20ce43b7850508263f4c6c44505807222244188585152a121c1d2927884b310048ba877b0dc90276414809c81830b4c95f85ba813b02740609038813b20ac28280c100722bec10383e304c202742f19175292a1dec8148b0904b22b1a04ec50501822bec04e941d161102763018a59013a019a282c0c10a0a1cd441587a4813b352c5cb8201013a2b1a3d2c03904c2180c52c8401140644c4416820115420e8c6da473588020304414884d1fad1b965da8aea8a0b0304200884d067220a4033874f22ea21543bc86310dbe08041b080c50bce3402060c5050182201c28280c10dca10046da833906c200a435c885522ea153472f8bb50fca171c433809920c20b0c82382c9083a10641f681510156057447388d901b60eb477a8747298a20b45478e3114b90306200885522ea153472f85050fca026419c80c1134e418482384191e0503068ba840110aa153472f8bb50a0a1b9404c90fb0182268c55d88c51166242c46d87350402084404e8a668e6b171c20083391b6a0d847a883a31de903068ba840110aa18c43bc85050dca0ce41f18e2b0e6a0d8406285eb0bce03042ff84bd20522de49f1806f00e2404488986b70b1a49c416095388e6b45d420088550c621b9487d854d1cbe026419c82010056084410588c51216406c0a886290cda3a744168a8f013a2972282c099080245d442a854d0a0a507487d8131135e2ed432688c5116620b448588e91536377c20c83a31b122e5c87582c50e3b01e40ae45059056100443388550c6245d43bc86e506720f8c5da850500ee1d3c4f9869f0bd612e425884f10dbe3a6c74c8dc88a0b219c57993f3105a1412372d39520551b0e5a08826813b00c43aa83d5065a180c2ff934c8133405427d8099013a19e4354469f818a200c1b045bb8d86434a2b7c4771f9114f636986cd093643f48a08fd1059a31da056cae5161e18f451d89bb13fe003c3f280ac865311e43098f330a7a12042b7831d8946217426a42078072038c57d82071612019c9ca832910562c0c38586030cae2c3c3bd9211058620b430784fb158e0c9c5638b031612019c132863113fe110c56b85a10639110e3ac80530a2602444ed432980724e5432b8b0f0caa019c4168631158e))))) (q (q (q (ReplayFast.packedGroup 6 0xf24297813f14e20dac1b491fd018a087c2888b53247914460228510827f14bc09f907f008a29a45328a5d0236159c2be8d0b14da53fc863848f14bd15f63238a648acf099c01d8a65130e299c31d8d0b1e7914be1e4836b01be0314022813f20fe0f241b494f313922d14288ca6514ce380c798413f808a41fc53283c9106e0da41b582230456031407480df298204fc28881fd0dae299c70191370ba638dc53845118956446436e413f89561cdc26c8c530a2204fc28a4505896617a2280c72b190913ee7fe82271ba513b61ab8854807f099c31b8e2710aa184c30b82d50a820604830403b89da00ec01f803913fe19e42fe44ed93ce16f4855430786820c1a263c267197a041428b886f07b60dec86144c382d2030a222caa71566452c5544401949e322454b43ed888a0fcc1fa816307d62ce45ae876e87d70afc15b816d02c614ac03943cf811a023c21e8b54876f1d5c8fb43ad96660e4e647886a8723323ca6f43618c9e159a176c101070a0e1c41281b316c1014613380271de20142169c32d07a62dd2164c861192e217a162c7511fed0a4e0b3807284cf3b8c337867909f5081e114933083eb035462341658952178a071c78f1f0502e67c783931b621e5c36e91b905fa186c9bd40afa12e0c5204ecb6d0e3e2c2203dc6ad25d501e603c8ab5013a02e405787c70ee2232c03d8e2b00f2038c036832b1f4a0ac400b941f26a2179433681c50376030c103846501be0ee49b940e3817202bc3e3877100f64bec0fa80e30f8e4bec3b7852d1c56232c0b2955d02d218a4118c429018507d6004907f202e03bc1b785e7137253ca05cc07b015e01e455a8b03000a2a2c05c823104ce14b40fa426794e60024586871b00e6530480b80ef1f3e0dbc52c816515420804aae823f1afa3c5c1174231817202bc03d8e2b001201e455a8005151607f407181f50a5a14cc039816525865574690832502d20dac40b8461033907d635b955d221d0596039816503ae0672071c84d03e902e60048079156a2c0c0028a8b03fa02bc03d884d058602e457283dd01c607d60628ae51a0232ba071c079156a2bec3568009161a29cc38d800515160dbc8fc820115421b3c19f915903e902e65398ab51f3e41fc5508a59067e08fc118407b815e01e405c807b0cb248440718207956a002427b87c71e1e1dc44388fa52aaa028c0f4c08706dd038e03d92110586038c57d8009017218c40578079156a2c0c0fe81e914e63c3c0fa8aa107724cc41b5821f0a5e021a0fac009161a26ec4ff8a3b067e08fc9e4885110aa4bcc6e68415082e1e142028577169907a6195809d078e0894998955b28362dda03dc0e315f6002458680b916da18c403c8ab5137627fc51d8ae510a221546a287850f0e101463b807b0d82125c60e8c031fd505768c386a480f717442ec85b900f63dd205cc0e315f618c46858b08815f01e455a809d015e02e43bc884d0af902e601e8afb00122c345b68b290ef2405c077848d180a1b4a057c00909d902760028a8a80f301e404cc2bd085a0fca03cc079109a002404c950d0f26003a04cc0790ef2213421792c30a6602643bb83f1124a18c44b7409980f2002442681b9001d01e64268009001e0a44690876f0a66459c00b407588ae0daa033c03d200a3022021c16b12490026415807500862c240338b0300122bec3a78a030a021b7456b848d1ae1002603a8cd900862c245878ca700862c24587877b16061c2c35680750012081c6d385e280eb20ac033939515e22b940218b091dae01d47e58ad7079e2c3c61f852515f501d603387590e8637b2021c0670526002641580430bfe180c02b8067158e0f54004832d17821d04184888680132b1c02185ff15ae2c0c301805714b2019c5849277161e20b455080091516130c57d877b1a7e081c03a866d1d3d01d6313852d0115010e7e6860514b220ac4168261154206a457840099606296455089bb147617fc56b8007899a04041d189911912131c74f8cf92719001604e8259000a2c34003840106721a741ae804314e63de4408802b030602648ba90cf10a9001e8488265008600ac04c840106722ed48ba885505a6153445980c111d2209c03a8007001207a49524075880221540218d89184607a43088006800b100442a864d22ea100442a854d00860b4c0158099067222cc46288e9121601dc13280c1104e00140578007001207a41f483ed083a0572003c04322ea0b4c20088550a9a026401588c5121622cc4748339203602e40ae807903560b12002c00500ea001c5da8390831b1abc41340af808645d4169840110aa153401580990a0a3cfa021c33908020d840148183013245d442a854d031a07d435c906108022154323833908020d848ba82c907da02ac82381ab10aa06346da80430762036c46a88e3176a0572021c33908020d848ba82c907da02ac8238855031a36d412c809d161a2b8420c804301b6235c48a8033076d010e17691750ef207d404e8d650672411c12c8b0d1586106454e841b08020d8416483ed015605440d580af018a36d41cf809902360eb402b8a6f0e6a1d2c419821d0dba395c57f84b1104e1ad435987a5018615940218016815f07d419c840106c221540c6863122ea1de417680c51b6a060c04e80990b9602bc1f582c9208e0fb40d5861102ba239c46c80db0236) (ReplayFast.packedGroup 6 0x20a40048c8f10561dc43b7852d0a6a13f40398fa505b20adc00985b906de3c3c3a08ea48b73004c0438f0f0e822a3a27ec82d088a11e454d852f0ede14d43b8829d0b7213f400945bb8bd6179c2ff90288b73025c15f84291916130a297c29d105a111423c8a9b105200246478b290cb240443b384fd002605ac47044fd905a20a423c8a9b088a20ac547874112ca3c3a14ec82d088a11e454d829d0f9613f49fd930d051614cc3c986590c5a189c333816b02a617ac4c285ff0a2300848d944fd905a11e454d87cb152a18dc27e8d050edd13f64168a950c6e37ec64784398a3a184a14ec82d08f22a6c22288290012400441588a71522280c14e93fb0a210a76415882d140611e454d8445114e2a443a390011052002479b8511053a52e427e83dd01de19644b28d231076179a14ec82d088a11e454d8fb7096220ac5018c2b0e8e20a421c829d24223c3c4f495a90ce2004a21cc82d088a11e454d8fb7096212e44158a031856404427889e908721dc2278c4f1044e0874214862500e6322c0614511a4f62a5227ec747094f30444e84479a00220a46848008888b20a4004882d200220ac1308a95088a35d454d444584ce00ec4168829001220ac1308a950d062a4c5a09001088a29d47e78f9910de0f6c2974445905a2a3c4168445152220a4004882b04c22a543418a930c7a2d0480083cb08f2215c54b447991361d4c1e588290012272ca28807310de3d4c0cb880e888b20b441480091056098454a8683152633348004439905a1ec44148393001110deac48f4f14d10fbe133803b099a2012172d453156108ee3bb85850aa903965818afb0d5a03920afc06d03b904fe4358d61117e2ccc55441378e362bf2056cc79045d00d602283c9006a00e483f8437026e04fc01a907f007201141e4811b0692139c28380ad0552057c1728413087210ec00b823b155219bc1f7423b8076099c2b287e51682139c19f8ed5070608d491081f3020a08ec6d98945088a01740c3815c888b099c01d8db311aa282406c86a50ba63b6211dc23b048a29aa172c0391126141c23484670396076419280170faa222433686a48553224c01c83c9179a10c47278e5b03b205dc00e81c781be0daa056c0390a0e390c05681c707de10c41f9826b1f721192135c2f90ec9071e01c8b870072141c1a48ed910aa214412f83e8815b099c2838b4107c60cfc0af80ad170e21447f884050f023b645ee826a815b0f8c0af8507168202b47f88405038d09ae030893308f1071e2fc8bfb1461057e283844510aa2e1c056c2670076141c5a08aef14e226dc2888ae2806b41fc056813f026e0f2408d803502be139c2dc81c704d619e4613886f2772104c1488b4f2a1a0fd45b5817309fa129c4f841c789ce16e415488ab106e145c6ec8bdd0b6a139c2ea848d0a9216ec19f93b905220b942e59005038e1b72172c2e5083e0f6c00b886d0cda14cc3d88b8516d5172e133803b06860d046a88b27060e13bc24b90e28b77099c01d85171bb22f742da916b232a15bc6d988b5164e24ac49d84a31eaa1ab408290d68b7318c4154826a8acf061473242a9a9020aa223cc5d122b615bc2a584a28553099c01d916b22de3bbc6d9892b232a36042da8bdd196619e423c917f098e128a135cae31bb219e4282415f826e04fc056803509ce3e2403c863110b62d4c0af826b184e2a9a135c2670076183c1e4948122de45ac135841916663c6c5f487b111861dc447482a9016109ae133803b265e2f842e88679116a43a42fb8c4f127613520afd0f1056e087c5a2867080f347f491e4035906e0114601807918960f240af8631006a41b203cc837001e01e458740ad827e046c41b826b20fe159c57885b90159159e08d85670b7322648fe83948acf00ec5a08ed70a0e21bc1ed84210a0a2bbc57190dd17c23bdc420817f1411141601d83db1b1e2eda1f7caa91cd22a9a135c13f008a139c135907f0792141416e836884d704fc022811b09ce0fbc1358505066210b46e745059dae0f2408d8b410a0a09ac1b580c501d2159c91e86310afb174c7af8ad88acf222c654426b84ce00ec5a08ed704d626ec5398af111162b9455a8511919e07cc5138e6484d700ec1338e9d10de21ac1ed8aaf15522a9c21087b9116a46f44a1826a8a0b20dc44e800f172a21ba1f7c60101da1414a6043e984ce2f7428840b187d20fbc0c080b08a5f10d46054511a2fa48ba09fc3c9027e41fc2dc413f879204fc54a836b20fe031477b8a92886f223c1ca885f03b610dc288413f808a159a09bc045027e0ea409b86011526323c2978a9500722a8410c8567153d04de09f83a9008a0f2483f81370a5e2a542be8c4b075216e65498c4906d6031486f85d28afb00e41e488370ace22747b4456787920dac1b480e90b7253cc91e8b39168a2d4c10f80de8a5f04fc1d4907f15260f2427cc6330b6e512209bc13f075241fc54983c903b614bc54f836b018a04dc54d90550f4e312c4328a950c6200da09bc3c9027e0ea41b580c520fe2a4c09b8ef7152904de09f83a9079214bc54f836904020dac09b81d903b600e4550857d0ace2a642dc8a9713ba13e480f45b997ae4e022b3c57d008a334c2b3457d808a20dc0fe90050acf53cc59c91b111961f72297c1cb027e0ea483f94ab191e1a92288c46f05be365a09fc04520fe)) (q (ReplayFast.packedGroup 6 0x1ec443a8ad5112f18dc414803d1dae497243ac5bd105200f476b8c688cc716f4414803d1dae02544158a832092198c6348a7a8cc755fc23cc1a91481006ea448829007a3b5c004882b003651f21ebca0f15d1027e2af88e8803723ec44b9489007a20a4004882d105621d43d8927710c211e4331801b013e2fbc21683951f8a0cc40cc8fa908de1ecc1eb8c6e88f320a401e8ed7012a11e400448fb912e0254414800908261064164801290eb20a401e8ed710ea002247cce2115b9210e5748b011086221e30b86131d3a221a47bc4fd052123862228290806300c46898a66898f21ac004430782020e9c1c3403b80760c1a133c03b098d001e13380068f4b099c3d240c184ce030246bc26720c114f6133803b0a79234601d826718e9069e13381a6825700ec133812a9197099c78048c58076099c7f0406b84ce00ec03548c38076099c75d48c18076099c79e48bf84ce00ec76040ff8076099c07f42cb84ce0b2a45ac2671d85148601d82670a4106fe133803b037d22ce01d8267181522c6133803b1c8113be01d84ee86c700ec13383628e03099c380468b84ce1a2a457c03b11f522b601d826718e522ae01d826713c922a6133803b1a1d226e133803b12610c7e01d8267063d222e01d8267224517ce01d82670be51c56133803b0e29221e13388f68533099c14c459b84ce00ec2cd444184ce00ec220410384ce040a43fc26728ad21f601d826710fd0336133803b0199090601d8267048108e61338238816b099c05a430d84ce0c32438c03b192121961338c6690bb099c67b485980763be242bc26716911e36133878c9093099c88b48418076307241ec267007655ca41dc26700763f0241cc03b04ce3f6a408c2671e15203e13391b4900f099c01d89f4813700ec04d4805807632b2401c267007631723ffc26700764bc20aac03b04ce05523f7c03b2281112601d826708911f76133803b21991f66133922e8fab099c91647c58076099c6ad476d807647123b2c26700763d623acc03b04ce3b9a3aac03b1eb91d4e1338a288e9f099c01d91288e8700ec8e747358076099c4d4472984ce00ec4cc471d807630d2385c267125d1b9613390948daf099c50a46b784ce43d234fc03b04ce403234ec03b1dd919c601d8f668ccf099c7bd463b80763d52312c03b04ce3efa308c26700763f0a302c03b04ce4112301c26700763c9a2f2c03b04ce401a2e5c03b141116ee01d90628b7300ec821455f807622ba297c03b1151144601d88ac89fb00ec5a344f18076099c59344cb8076099c6a8444584ce00ec6d944438076099c45a43fb8076099c461407f8076099c03f43d584ce22ca16bc267118901861338060853f099c460429d84ce2d2a148c26718ed0a2e1338a0c84c300ec1338e18812f099c596403d807a20ac414800927fe0254414803d00123d9474e80131c5a025a110cbd117c900f64158261007a17fc45388292146088414f8f0f00260a2c2f38445124a41743a986f8851720ac130803d0bfe0a741108829053e3c3c00982912a1a10b400b8413001248446bd828a853f08844158261007a17fc14e80951052002441683d5213e19e414f9211064e110c3f08e9d002654342098282853f20a400490a31056098401e88a707aa19e44168445026508864158261007a17fc14e808b04410a7632a8bec844320ac130803d114e17fc1e58d9f04410a165358d0914d9088641480090cf220b44158be50266104c73781b9a9e60fca01ec1b91056098401e9131044248447159177202214b4039828501de088c261816908525312142c82b04c206e401e8221242245dc808852d1c5644c42788073105208b47de953102d6370c6964221837200f48988829044e08ac16c8221168a19c47de41b990560984414882d03720a743e584e3050a01c43ca85ad07f640449e387752822004c8dc8d2505ae0a7c02c8f0f0e520dbc8ee89f1010d0a7e3aa881f107a0a7a1fdc1b9053a34843d8882900121db4265817119de0fea265c29d0f62025441480091666004a142c1b9053a34844158261012a20a400492110d6e14b43b68073050a3b3433684799d3a004a14ec1b91056098404b829d242211e480886270ede132c288898488f306e414e92fb1056098490880951052002404b8013083240a42dd901701d62f3ca73429d8f2a27b43b88d9505ae206c41c8818812f20ac130809727ee27f402192fa837306e441588290012025414e93ff088a309c99f444590560984414844500e214b4889929b13f6404474d85890abe2e142f58b2f017d1116414882b2a1a10b4217801729da14cca38429d9052002433c882b04c2025432a8c272a7a004a0dcc82b04c2522432b8f871076552481489fb0c5a1e7c0a94095905a06e454f809521462a3a04ac82d1052002454a8683012a06e454f9489105604ca04ac82d03722a7ca448a9b200220a4004829d012a35d454a4095812a010a14ec82d03722a7c59c8e71151d06e64168c8f09fa2a546fd8637087220b423c8a9b105200240dc8e2d1d6506e614e882d08f22a6c222801303720af400b82bf056e058c1fa8995151d06e63ba8777165206e47038d20888b20b422284791536323c4158a8f0a5e0f563a0803107aa0cb43e685ff110d14be41480091e1e25946768eb289fb20a40048e2d0a5e20b422284791536) (q (ReplayFast.packedGroup 6 0x1dc43ba93ef0b0e077400b941b05fe0d9423240d1a4d231643b887751df654a2021cdbf008603444318dd3056e332c609845900820daa068cdbf0f2e2ce43ce8ec701de022c22c81b906dd00ce93b8c5903fa00cc021841b18b249dc93489f31b7e07340fe8033008603443188dd305860b2c15b885b09222b2c5748a4d1346073c2d087b31bc61fd4220830f15ce226c4f282270ec512466bb8688859726bc5688a5315fa1fe457589eb1e86378c873855b0f7e2382068cc5913e607f401982cb008649a4431923d118e1de40bd8a2f091203445688afd0ff22bd47a18c0d24362e4424684910416084c2f58291053e031427e8755067a22fa021c657008648f2165ca851f8a358453f8c310ef21372019c1fd18b200cc1658fc51ac229fa165cc5924ee07340fe803308360b2c4d78ad114a62bf43fc8aaf15d62f2c7e783b10ab63d0c19c8603058648ac6e98f08859727cc0fe803305961a242b6853d118d15b693b89f303fa3164019841b05961a24068877910c614f63188d7688372c1457f8d7515d900ce0fe81cd24ee27cc62c8657118e48f4431817b0ef200cc5828ad3299a2bfa019c41b00661374542441b954a2abc20d8aac8067122419c803315a2294c57e8af51bae3f3c1d88b5b243648ac222849b052100ce01983b11492294420dc7b30a0100ce01990b71bae45ec222890d08361fcc3fb87b30b422b3a20dcb3b015d0b2e5658ae914fe2aa42d087b3006621ac5df867f0cfa106c22291970fea243405741cf90c630c43188acb149a16848a640d198b207f44f984dd039a49a416583b10a7a073c0bd80d118fe2ce491e86311ba60c9c2b682b7113608041af88251ebd15b6318856d1121073e344853d039e0f8c2ce46899aea2b3a2cecd610f6616843398bcb284e1fdc6108413077e394226eca7b1f8a1402165c60f139e33a452841cf8c1e1224940853d04ca073c3d9882919d21fc434484dd12ce16742228d470521073e9408acf0b4214043398bcb0fee1eec6108f4310ae073c16582cd233a22ca29ec3b1091220e45678af314d61684108804b0fee280429e48398c1e33a426e8cf513a507f60fe89f684670a7441c41fda4ee49a462c81fd13ca03943bc8c30839b27cc9348c59046627f456b8b031ade35a42468af122ba03ac0e649fd82363424567867919be30840c4917b10d61eec85685ca93f706bc45949f7a4d22b5c57889f59ad22c0a4f9d27718b21c244f2830493e31ecc67549eb95d63584584412d81d604b24f3c95d10c527963cb8f8f0dba12e42588c311f62231c16c8dd2856b197c6e98657056a3a2a4f1c3af227d04b61e9812c8f9b098c69287cd0ee10f3602983cd183638a24edc31705ae244246fc8df0995273626d85a90a3106f60da81bd02990f1602983c50b4a005c12989b900e612cc28d85590bc527160878b228b4b014c1e285a500e6028425489b9049e523478249b985460b7415245a58966169428d41bb9d9e10a427281bb029926b63dc84f0935310c455d49a1812202342724999911e36fc5d48af713322a1c4178ae100722bb42db883115fe1ab43b08a9c9333223c4308e3d033647e40ca8bcd05ca2ea457b8dbf15c220bc8cc8afe930b132c5d982468063209401849658cde293249fcba3099524c60308932912f225c28f44fb8ea219845eb84fa925f03bc4ea49258a46138a48ec21b2319242604385e6914f216ca2e8b389137218c1718dd2912f241c278436d81da0f34114836c85bf348c9d28a330b590a8616f82a090eb301c44d46958d2a4cc2421c0ef223120b60778e8f00e520ae075819c90531ecc84b87f2841b0834203919c8e8f086c5ef474182e618b238ec21f077a071a263d2730cde00e4576437d9dba29bc66a8a9c8593088c8784095911e10c4164403d90460ea4455871d180e132a018c37d0bf5006e00d8031158a00f40188abb098e046c4148ed7012a04c400444c7806200f404a84c70062291a263c10106ce2aea1e5c3f3056e4dc41fa84691cb6076475989cd00e500c600d83cb006220a401e882b0e822b542638a572afe27123a0cd6916011be66f985108cc70ad403944c7812a20a401e8ed719810f2e01885bd105200f476b809516c220a40048031007a3b5c04a81318c6e16f40f9850480630254414803d1dae00244158ae900622b648908a4d026255fc6748aea82632ba46668aca806300f44158ae9026220a404a8031159627cc1e58ae70e8e1be452680572a362e2c7928a66879700f44158ae900622b2c41489f30262025441686ad0e1e46fc61987b10e823802018c131007a20a4004882b15d202542ff88a715ce34240188aea826320a401e8ed7012a20ac0988a7f0796131c3318f2115d22b2c78a84cd1bb62932331c03d026220ac4148ed716820f5c01e813115b2131c4148ed7012a55fc8908a4c898f00f4415882913e504c604a866310ea04c40d48896826320a42de803d1dae02545b0882b1052006c43a803d098e16f476b8095001204c43d989ab1085131e414803d1dae131a44bc829079600244159115266d21d6414803d1dae002443a889710d521d600d88752afe02540d48a56912f1ec444b4901a9e61dc244bc5bd112d23ee28884ca90eb16f4414803d1dae002443a886b0f6220ac00d8897160121d6414803d1dae002443585bd0036) (ReplayFast.packedGroup 6 0x2bb403d8a9507562934501c0ed26cd203e10095270bd501ee407807b15d527ee7368ae6901f2aec40785a5138b0e7c88a480f873e16944e28acb00362bb469a8ae70e4a20c4578880f155210aca5383f5036a2ffa4e2c5a500362bb41e68a4d07562aec54a8d3515ce01ec575883115e220cc574870d101e2aa421588a587ea37bca53480f80362bb44d190911a0e375c4198ae90ff71ab4a9d88b0879b011430083cd241901ee2d2839f00f64454526407b8b4a0e7c00d8aed07562aec54a8e6d06d220cc573820100f62ba22d2c01b15da29fc1d783a50762299c52687fb00362a5455d8a7f15da27ec2738601025a27142d28aeb078a1d143a88ae915ce22943bd921b25d6084c40743c58c0204b44e283c48b4b18043ab85a4938b07644e249fb952a1cd45658a95000a20c45788ed717ca3f3c6ee83db13f527fe36689d786aa214a478c00515511fee56c884d0a0e21541ab8cae8d23079c1a08380839f1a44371412b9a122bc4356801b15da268c55d88f114fe4bac10090810ff6073c5268a3d26622a541d5812b15521b9419f8445082e384a095ca4d00362bb455d9331152a0eac5ef8bcd06de299c8e1819f1d0e04aa362c18b1021073e10086c5039e2b62478c6ad00362bb438986cd00362bb4356840708121c4c4d1908111e2328440748f1a292215c649880e914b1ab41628ae68abf157c478484ba1f6268c87e835b10aa214c41283370676153454a829109fa20dc36784730bee20c476b483780362bb4386873590662ba238ac6b50a211b1600d8aed0e6a2b2c41b8201252907b600d8aed0e3e1dec2d189a30d8a29fc204835904220cdc2e9871503da462a362cabb05a2006c576871f0e6a2b2c3bd85a306e6268c1a48035149a399c1b0829110220cfc41386c510961fba39ac77b00362bb438f85a30402268c9318853093a458c63682d128aa03141ac86b10d5e29fc43f873506e2032455d83c9149920de01a8aba84ff3f6413f4767882e39d445587b500791bfe573803915f517fe08383830aab06cc65e44ff8baa515406c438f97c211147308290851b0f4c06e814480cf1cdc604877900ce28443cb911909fe322c4a8828d082620bc1c7428d89fe20cc39b8c0900ce44643c78797096e3fdc2ff86e10ef220bc44e828c89ff1cdc604878f096e1ff43b38554851b13fc5088c8b12a206641c7828d07ea2f422aac0670e6e12dc37084d90dfe09f4383428d88d20a3423544ff832a064c4a8438f8c62196427f40678e6e30243c7873718121e5c39b8ff70c02015437f85ff096e28ac3708555044620bc4ea889d01de17ac0cc819506d6030c1c78067106609ac1f088a5022d0e3e1c792d5255211ac1f046ff896e1cdc604827b0ffa15ecaba45558e6e3fdc3008055096e28ac37089d71e7227a401080678e6e3fdc2ff84b71812019c37f870709b6155237fc7db2aea1bfc28a44cf906e2c4c26782ba93fb1dd43b893ef0b0e2cfa4fbc21d0e72358a4f9c5e30bce12cc645807293e33f7c77788b293d73f7c28249d3865a153c0454595a32e0a72145c28b0c02323c4e980391bf62a4454a898f0c6e3d0c3518595139e18dc713885505aa24b446b806112863bac059428b80360a2c30649cf8c6e337a145c28b14ba00e46fd8a43152a0d9c07d89eb002a323c2738a9f139e389c54b877905b5274e4f58a9e932b570488c43118d5a2ff417989848517274c54b828b0f1e20bc54c8d65152200e46b48a94851700e454a89d3152e2a6c4ca801b153a1cb4132898f0c0212dc5218ec5191e1a141b380150ab603ec4f88d6b0dc62a641008b9f09a20a2c138827306220c4c09085bb0d5127c63bc87971c4e2a7a4e9c9d313d749a454749d393a62a6c01c8a950a4a2a7a4e9c039152a37ec4ca84e70c02290c64783671a2203ec4e78c59151d273e4c78a9f0c6e389c3098785090202ca4cac0391bf6323c417939092cf337c54845b99b1e1a8c42888550b72151c3ec47f990424972000c00b00021fe2328c54b11ad07b6328864f0baa0d7c1ae8e8103da101c7f7829e887710ec1cb4027804e00ac13b49319a0e21ac3de860310dd247e1258bb3053d0c5619b90ec85d7017c2c98f950efa167c31a87f70d460bac33a8315121b01fc48845a58b4a04bc00b48f787a63822405c465101611a245fc5c1012d226e87d829091232f4c1fa83f9056e265241cc55f11b5175e01680290bad20a628f8de88293072c0a447f99262128a274cf3317ba13a4698417f8ce621bc1ed8fcf0c2e06ac459415b891a303a055c0ab02fe056a3cecc150c2d1a2606a88c08b3b1014301456d82da0fd229ed00f0fdd13761ed84f0897b093c928449195c6141c6de444197e21114a8b441b89421b3a1b2ceb10b961aa20a1c30102850bfe0fc825c85971e8ca7d4263819e035c47b41fd9b2a1dca0dcc43b03c103466df803301a2216c3cb8b390f3a03bcae085eb097a008404589c881a300cc02189f324d249dc62c8c3110c60ad46e985e101a20b64158933104c6073c02b891f037204cc0e6813e83732b5c5848a5915f6039453981b90b421b247ce41cf8792568a0e6c9f10ff106e65868ad7160629645398aa1047e50a2068c03318b249a443186611ba641fc06881b923f2197c04585e11862010c93b87710f6204fc5868b0315f629cca058aa08373)))) (q (q (ReplayFast.packedGroup 6 0x28b45548ed717ca0b3c2dc8b4f082641fc31883f307ea0a4c6f78eb30ede309467984ce84771b9c09f8127152a08ec283882f047908ee41780210fca1b9c09f8aef003601ec0938a950692268c578924f22f637645168443155224ec83f8a4d1dae2f947438ca516c2283c2dc8ddb08261ec42df82350c6213541f983f51c5e139c14993d90ede1b540ac412790660ee41b9813f15de0d244d18ae904762bc476b8be51f9e0b3c67485b907b6104c0938aeb0c9639b4573883d1166056c0cf8bff184908ee1b98ca2827f04fc11d8af105ee2bac76b8ce90e6904fe11d8af105ee2bac54a813f0dce0e0c4f38631184e2aa4021823c870708ec578839500f20e0c56c8e870b990e0e1ca923d10c60bdc575823b152a04fc1c18021099f03bc4e4836e872b2a5411d8af10c620e540218a32872b0bdc575823b152a04fc373823c87071b9c46386310bc208f656c8af116823b5c6578dd916c2337c2b386a4827f2a5411d8af105ee2bac00d8aed13462ba40e687b3027e299c1d4823f25e62b9c11e88c719c2386c37a841f0c621784410847f0dd62b6467485d30e160966054852e827f27ec9cf80c5078e0bdc575823b15e22ba43d981cd152a006c57689a30d5a04fc021836915b208045fc86cd18c21de45658863006a18c4526857d1bc654ec3ea423b85ee006c576926919ca223c56c83950c622ea442f84cf02f6066c573877923f231ec54a849f092e20bc5748b910d5a08048c583710e520f1c533415b909a0f2483f815b06d507ee0f9885110a61934168887c839b006c5768ae90e1a1c6c0c1c5a515cd00860c18a3b15de060c01081cd15ce20c40fd89a9155107ee54a807b00362bb40c18021082628dc5748259067e29fc9e483830446299c65c8e86839b01ec00d8aed030600842098a3715d21ab40e68aa904b229fc4188a95067e39d41c18a671d0e086c65c41cd830626a401041838042104c51b8ae900362bb44d18af103060afc0fd8aef177e2bac4368b4f17d21ec433f8eb50ee205ec3bc878f10a62b9c38688b105a22e420c1ca3715d200842098af1155221e4573818315de21bc436823b0399060e00d8aed134621bc33f867d21220e62010ca3715d2006c57689a303062b9c4408aef00422bc47e78e151552341c6eb90911161008670a8831152a060c5738a3715d2220457786ad004207944d18aa9067e209c43886e51339220651d81fb9dae28ec51b81fb04762baa0fdcaf119d22ba20c1c021146e2ba44408e151552060c53f81fb044626544cecaeb072e2aea4cac9950dc6123425b8d6f1595060e55d9269072e2bbc0c18aea910328bc43ccaf110f22bbc51b816f056a231a43cc01b15da28dc57489a3000a29fc1118dd71f9e2d6c22286e515d61e3c61b8a671e562a549988aba8733341c45841fb946e2ba400d8aed0e122824386839914ce2844573402183f6008211dcc59157507ee3d8866d1102289a010ca3715d207940108e15047607ec51e8aef0d26267443c876f0b0a14dc2a98b1300362bbc03d8aa90d262674418876f152a00142c28537067e29fc2438eaf0dc64f6440a8ae70eae28e45334b13955219b44d18aeb000a1b9453f869310e220c41eb85f9241a3a1a51eca3b0d2526763bc8aa915de45d453f836915760f241dc83c7149a2a544ce8a66947749a455d4a37905e2bc46fe8af110662a5470a8a33984e2aa2517ce15155128b619f841900f6268c74e867f0cfa45ac456880293e743ec108829114021fbc9754555835e15520b2c16513e528ae2219086945303cc1b74a2790d62bc2510c33722d50fae1f983eb0edd2876149876e87d70fd4149c2bd056e0fac00b85270a620a4a50ac2bd056e006c576819f094a005c54a85270a620a4c4c04989a49e13c2216c42d1311283e54a8a4d1d0e3932506c8331529282600d8aed0e621c6c3938acb15d2019c57349db865a0f1c23349318f0a0a7248fc0f3130116967368a66859f21344d185070b71049e2d283b91d8e299c4988acb26620804167869500e647e457394f305c2087c0628127010d0b3e00d8aed00f6299c4988acb0e62012c998820104e620c45048af112fa0b9c08d8373134614e4167891f10aa18c425c93d8923f0c3c1a482cd1212204414e85651bae13c2167c53900e20b9c10089a315ce08bc0f282cf10a62e44166891e859f0b3c3bd89da94133f4479d493187720da48fc8a092676088c29c883115ce2bc46fe8af113463854554883321222ba476b89309413046c1dc8ec7010e282434a822b139628342198909255e4aa40468f5b0739283626b8be2941312a408d822f05ba242426b8df892130ee4219846517fe06dc046839d10660bfa093c01b15da1c9c1dc807b009635f411a812701ee0e7421985310ee920de5ec89088d8342dc11cc4450471169655d907f149901ee2d2801b15da01ec53383a9152a0ecc526839f109a0dac79a815b818a2cd456c407b8b4a213403d8ad90a0e1b045738229157621443bc92ef02b61b8a360c5a500362bb436087251596282441b8a949413006c57683ab1576011452646c180f621342838abb10a21dec3c28787003601ec56c8aed109a141c2d2839f1346215450486c1093a2b2c0228a4d07562a54419883115d22bc4aa5953b1fbe1104a8388b0941317442ec80c529463dd203dc01b0b4a) (ReplayFast.packedGroup 6 0x2fcc875841308463b940e5884b0392084410580f704922642122c03315d220bc57882419dae0f6a11ec2111ef908ee116803315d200c453f813f15de01ec0028aa9105e07b457587c71cbe2bc44d18fdf10a22154777877905aa1dbc3b8829d057e13c4149898114422a52116c03315d204fc577882f0c9621442a38ed70d4507b676b803315d22bc40f68dd9141907b609f8aef15e20f6c0188a7f1a82397c4d181ed0b760a7432586a283db2bc48bd84dc839b00cc574882f0d2504fe0198ae910662a5417b803114fe006c57683a5066e00cc574813f105e2bc44398dd9109a268c57581cd0b8e07b45738955045a18c4431923d0ef205ec11985bb0d521fc43dc84f10b9606fc2e08b608467017c109865306be2cf429e894a845b0e9419b88731bb2337c6c086a50b3e166427884451c8a08b42dd8701042634aa116c92d030a0d720f6c13f00662ba403388c71ed62b2a0e6c13f006229fc0198ae9105e2bc46ec89a315b22d048908f1304ce2b9c463863119be39920c1c5bb11961aa20b6c46908ca2264135415b9b9602c209fc03315d220bc76b40a99c2a0fd41f9816d057a3b9201dc5530edd00ce01d8aef05ee2bac019803b15de02a404a8cfc8153006c57680a915b2134c3898b4100762bbc01983e3006229fc4d1855504c204fc578888f17522b9c947886505e213c209fc867027d05060738240806700c453f8aa9067200cc57386ad0d8602a601d8aef24d202a209fcaf11dae33a2019c03b15de00cc03ac88f175100ce01d8aef00622aa4787803315961d4417e40338062006c5768aa91e1e0994578803300762bbc273871924be1d2c5ad8dd71f9e2bac03f87b30b42244482d403380762bbc373803100662aa401d8aef006201d467280a995e23b5c6748c5915d501d66e984fb0f5a499a01dc03114fe23c400d8aed006229fc4d1803b01522bc472f8fcf00ea2b9cab690fb116204ae14e867f215a251c43781af242d049e32585cb0d5503e636f8819065a08b205ace970edd01d600d8aed00762bac03a8ad901523fe4565871915e23f3c1f186e717ca3b5c6528ddd099a0bd41eb81af116620841bf86f2815301ec0188a7f1346328c19b80a91cbe049c07c80b5023618c442888550d4a1a8c20384e10a8e232a093c5c10b7e19dc33d85f1012e264205ac0a9194601ec0188a7f016a03e62e085bf06e6268c5268a0f050633e4003823f0486025c43892b7204502d601d8aeb0f924fdc03a8ad90042328c218889300362bb44d180f9159602d424685e30bd605041e540a98076328c1b98aeb086201d456c86e7015218c401083970f9219b41eb85f927ee3a1c07cc60102c902a601d8aeb086201d456c88510ef200843e483ea80eb39840188a7f0c8e01d42e389a310aa101c05440c1880e1e0c3f6403b806229fc01d8ad9109a141c03a89a304be3504054cb41104e174c35a86b304c501d61a88854807700c453f80750f662bc401d8337144500ee0188a7f003601ec01d826500ea397c4d18d4101520d7442a885306b618c4325877b01820a7c573882711b21cba054c03114fe350472f87b70f6a268c0548781109e08ca054c03114fe006c576807b1a82099438989a310a204ac318864b15ce215c6508acb0ea212dc4a88b6f0dc101d601d826500362bb40188a7f0e2601d407c8d411cbe02a207cc59f20d502a600d8aed0e2601ec4d1885705ce0ba4378886d10462bc41c08a2280eb006c57687130fe63d8c3bc877b15960b6c573403b87c6299c01d8a9500ea20c46528af080eb2a543d9883115e100ee00d8aed006229fc03d871313460cdc11f86fd041a0e041c28ae7035e00841308e1b14321acc72a84490ef21e0414f8511014e02a42588b70806304fc577807b024e08ec57481cd03060f8c01d8aeb00ea41fc07c8a67152a08fc526801b15da268c743803111560bb413040f980762bac11d8ae9027e2bbc736838317bd00c65b38387104620941a08343006209140f986d680eb00ec575818307c608ec574813f15de006c576807b024e2a544d18ad903da2b9c7368a67047e2d040ad88ab1d0e07cc13083868077060c0938a9500761f242188075072e2d04154866d16c2293201dc7e503060f8c11d81cd15d204fc577807b024e2a541a489a315e237647e7815d088a13c42658395004241fc52680750f621f2c6908e1b085a0fd46f7816d184a11c4533852f007608fc07c40758042060c11e93f700ea2ca43c780ef059d01d63b787710af614c4149808700ea0fd21cacaef15b2141c94e805d10a9057620f924280bb0b5448c894512ae102c02e818b030e05743c4418384762ba40938a9515520e545788dd91f9e060a1cac395024e2a54554833f027e2bbc84889a3099e2b642838b41232632cc428915b08061942267c39515d6224c0938a9515520cfc11d8ae9027e2bbc03d907f149a3a1c5b38385082608fc4ed8a66872b049c54a8aa9067e04fc11d8ae915de006c576807b13460e545738e6d14ce1d9c5b143958ef6214c095c12b199107b603d877b17ce07b43f6438384022f9c57342cf86de0dac1e3822e847b10b470a83f307ea0af41498ee502c63aca0c1c23b15d204fc577801b15da049c54a89a321223cac1cc818282bb176424e815c847720bc11d8aeb0f8e1b9c09f8aef024e2a541a489a315e2)) (q (ReplayFast.packedGroup 6 0x12bc25a85510f62497c3a08d61004107563a58f8f043a3f743d0810f050e07543d285c5258e066c43147a58956037470e47678eae04bc02981bb1eca0c6c2c885a90d52005c0e5810f299206f40e4431b80a61d5c18d8519011e131468e9034892b1e449fd8495002d1d8e6b284b70c022dec60846f18e261bc23aed2ed160d0c9640c8815064a159a3adca9f29562142174c0731b6e0b3a00dc01b05d11cd600d936086fb006c1be42bb80360aea263c01b098d1cbe00d89988e53006ca25400f8036003a172c01b05c91c2e00d87a48dfb006c75b40e580360392011c01b004513de00d84f6860b006c18245db8036176a375c01b2a9d1b9600d93d88dc3006c9c546c380364f42306c01b24b5182e00d937c8c0f006c78f45c58036181a1f0c01b07c116ee00d8a6e8b4b006c4d94599803622822c7c01b0c150f7e00d83de8b0f006c54e457d80362c122bdc01b1139159e00d889e8acb006c585456180362b4a2aac01b0c19148e00d8ae08a0f006c54344dd8036295226ac01b1069121e00d876288db006c57f445b80361d6a22bc01b15ed114600d875c8877006c58a43e7805a32cc4cf43978c6e2a220c9d4850029018e268843b23bd00ce00d8cab007200cc58580630ef2006c768885080c732ac01987c920ae1352019c03300721f940c98abd158a31c4031882f157e20c400d870d0d5a265c01c802110ce2a3c8fa833710aa214420484070f0a0a4414f882712721d541218e1b17fa15dc60387c280c7064c0198abd00c600e401083e3158a31c44cb8f6507cd064e03183e3006600e401087e5106220bc2188193072e19b42288a8913162a0431b83e79c4e363c1f3885488a300e401085bd185e11445808af315320e9419b882721ee389c6c789770d5e1e140f9887c88a330bc2288af91d1a389c6c789770c2615046348b9f048a1a8a228cc2f0d5a209c19b8a9f0897389c3c280b283271f249fb84311c2a00cc5e682cf099e064c5944063905e20c401980390042018c4c98ab3151a2ab455585bd0cde1ab44138e271b1e0cdc5da83e78f0a1f62031c039004216f44178831006600e401080630cde0f9a031cb01153e018c57c43e78f9200e401086370c2e1fe45da83e7104d10ee17987c287171abc358887c86371d5c18d428380362b0a08cc01b25222b0a019c03305060462181c0f706cd0a0e1c587c90f1e345c3b782931799046665587c90f1e1dbc28e80390042219c08c8c030a0e3d94309411987161f243c780331a2e1dbc149824110f60fd2019c11908a21f243c7876f071600e4010843b0e921ccc6ca803301461b8c2a8937b06060e5c449883121b6115c20980731d8e16f45038965191e0a0c6e343038f921e3c3b78039071610ec3a4873300422adc01dcd69157d00ce00d87c90f1e1dbc01c838b08761d246ca81190c1a1474048830305f24f34243803300763d9426e443b8f1e10ea08cc7c90f1e1dbc1c5803902321d2421dc6df08da3f7208cc7c90f1e1dbc1c58d9508961f243c7876f1b2a11441c5874b00b2148c1cb889310624f3421d90db08ae206c05182c108b61b8c08c814d26f6177c0a245238f921e3c3b7882f1b2a14741c592e5111a3d9401c8021068600e401085bd0c6e36e2228c7c90f1e1dbc1c580390b0a2684243845089bb00e40108507143e184a26ac01b007200842de84c716163b44309438b8f1e0e2a267ca1d0ee111263e1844312d510f6291801688174c842fb43eb8fae005a069c5d10ba6034c44543d78c023fda1e5c60115710e8633e88ac872b00e4010431587420cdc4c8915f062a08dc47d4387835228fa1c1c63315710dfe6e982b707ed055e2b081568077178c742856100750d0e2de861285fb163c00b42ed96fe01ca12ec2bd04b9004e0098ab08013002458642e98056082c1088a6105d220cc5e88bcb09ed0ba61748cc5104d0ba62e185c50a5e2b1c3398bcb10d62afc3de8605154505966e9816485cf479c3ba877116aa161c21e4261842245244f1835b03161c02122c29d216109063c787711aca1dbc6ca92e48043008455d422da53232c20f6cdbb25b907361de8dbb1b35058e3009068827f20848aa40f9853e222c46c84fe8153204c250408590c601ee04283f280671f24446888910364c3c75785ac80630cf42884021806229fc09f8aef00662ba40e680051552268c4178af11cbe07b4575822d01f2214c20382d7053a25a40108b29047601ec5c182bd048a13c42f288030ea615945f9811b08260dcc05480170396058c08a81c880f700cc09f8aef15d200c453f882f15e207b411689a31cbe03e4429840705ae25a411d824100f508ee33f8e5910d501ee010876b00662ba40188a7f027e2bbc0028aa9105e07b44d1822d1cbe2bc407c8853080e0a7411d85070c6213c42f288030aca046c20984871ce60fda010c13f15de01ec0198ae9006229fc0028aa9105e2bc411d8507004207b457587c70ede1dc41498a1513022a5419b916b1006104c1fa40f9827e08ec2838021006229fc577803315d20014554882f03da2bac3e393f70ef21dbc13090fb15ce1ccc0338d9501f109860188a7f027e2bbc03d803315d207340028aa9105e2bc40f68aeb0f8e1de43b7823b0a0e00843b88a15052600bc427822d1cbe268c14f82d7053a235c5d98927048a13c42f288030aca) (q (ReplayFast.packedGroup 6 0xde01b92690e6900de1ca858709fe22141be8a9f0c6e00dc4a88d0b098500de1ca8a9f0c6e031401b849489ff0df41cf830386063872180cd2906fa046c4428495029616540298f33098a08640a485b50f663f643dd83011bae07cc54c8a8d0e8a14542468cb3153e18c4319923d118e316c190c16b00410c067998cbd0b6a0c7c26583a5020a23645d1873b09fd052e8de86790e5616847588c2117f645ec65e81a3119638342e54149892a0df469485911902052404785af0b621564029814b038234c4010414b9a520c0407b92f706ce04ba0a4cc810b2212544428d29073e25940a5857f064217142ca85b30ab234c41ca812f0666388c33c814918410c860a5857f092a1644640896506fa34a40298301892a0e7c6988395066619e46c086a90c62072c9a0812e829712542c88c8112ca0df46948011073e16bc2d8801709ca01c42ac805306420c04942850d0296388c698812e860300441be8017064234a42d880532aea32041cf8751054a0c24180877292cb03dc4b283a5191e32f24b2c0f71b8e32f209cc05309560a3409c493f8b7a35841ed843523da3f6449f492d925a0b5414f41a78cde069a4abc349075e04323f0c3b10fc125563a883d692a31d441458ff6929705cc3144841a3b621022c5c5190b1648224a3c17107e925161d184dc9277272ca2892e0924f0dac1b7822907c11f4e255813b051b076c1464323898e21ba0eac7390fa6095419187071032075436e491d89621b72478c7391c21228632e88a091bf05cc06148c58ce616e23a6c5ab0e9922b682e85eb0bce12dc2aa48a18cb601ca00ec177003a037a44fc64919f522760c893e70041223606487b691173c3448e46ed8dda29b43988ad09113014c5d248819822359243fc6dd0dc61d444f4487b90e629e243cc1050a5d21ce4188a7513160e546e381a906ce00cc542887315120e5c7138d8f10aa0b54518487380ea21cc41880951a7521ce44783951b7e20bc53e896d23ad2196083803c90bf0d241d88615000a295a42cce37195d212e2da8679195e2f8421a83db0cce13c2424c68d14263772274c53303210e2e410838a863319bc27440af815e0c62001c33b0005086633c8218907b208c740481b8856206a349c5b71701133e68b84ce85f7223c17d466980da4d5a307c60f0cd119963078664803f183c00f401d8c1e00720bbc60f02ed14de30785368c5b183c34940218c5a0082314c629004105ce0b9802082d305a4010461f8c3e008232ac6550041196632c80208cbb197401046238c4600820b5c16b004105c60b880208caf195c01045298a52008232dc65b004114ce29980208a6b14d4010452d8a5a00821c5c823071513a631984e88e2300a44624027804e2122345c71119c5000e001868a819b03341ae4835874a28820dfd1c7037d206e1e08de48ff318f464c40f58e8a03d23f8c75713a5124630784908b3b100c2ce47ed87c604ca2f6c5ed0ac91f8e74485648faf56642b242878e960a1a3e4c70d1721098e01482628f871cc47ce43cf93860f3a07fc97301fd04e63a8813882171d1408547b7805a222a3d6c02b10fd0ef6016885883db0ef40f6412d8c0204b23d2c73d1399118e3e884628f3b0eec58b47678ea2558a13dc73704f50a4e15f82928e8330bc2d243dd8f360f7204ec09d001118be6ac858689ef00cc27b462b8fc6148a313d5910ac91856a7b80128b2b53942b044c3a7aa115a24ace0f0a450f2e9a4801286674dac004431ba3a61592179cebf00110a8e61485a484a72c6429141df9636141a0eac4851b51043608685ba8073337c610864d0c9635041ed90ad0bc9004639a8b111eca004455b87191ad2426c01c80210f7a3d5a01ccf6514f2004455b871907621cd41b984cd1bba35a463480211042170401c82f3158e284c18641918c4e0082097c62b004101f62d081d311da23bc45d804d22da13cc2e588130f6e1652008cedf0e6a3d9400887570665004676f873514f20ec4523839f025e094c03e80f7021e00447b286e706360a8c1b3861480fb29e476f83b1148e3d94029839f00fa023c81a8601157206441518ac7007200841c18b7c832301f453c8edf0b520ec452380531eca0e7c04790350c022ae42da8f33098a14542468cb30baa18c41c180c5004205140ef8191223d01f60978edf0e6a094c03e8f6503aa0cce1518831158d0a8e6748ac083ab1cd453c8f6503aa2b1400282a3087e2a8a151cac5000a2a8c4ef802118e216f43ce412f94f23b7c39a83b1148e0e7c199812f07960e74151801703aa10fc562800515450a8e1cf87351dbe29e41d88a4707960ccc02989b905463d9404785a9206a180424a821d157216d42fb84c50a2a123425584b5196617540398383018a130c010449594f20ec4523839f0e6a3b7c1e58053011e40d43008ab9066616a4151820113722af438686ad10622b1c3b687650d9e2b14010848d16a63bfc28a43cb866604bc37380f7021e004418dc5a91eca32f41e5831a8667014c4dc82a51eca0ccc81380911a9a03dc65e85fd157213143008608859718bc01041d58e6a2c4465586e70e6a0ec45238f65033e023476f8373073e2b1c0848ab70ece180455c85b503aa2af4356876500423bf424a8aa282131c64266909902121ef43df88de83ab171c3a58f8f1fba08740ea82cb1192) (ReplayFast.packedGroup 6 0x1254194865d0b5d0ca627383370b4a1de42db86730c66362c5ab8c7b0652209a2d7c1db01ba0e46613801286af1cd41be800100fa130c0c1835506ae0e421d1c1db0cba03721c8c37d00fa0004283833709861cd41cf88270d7a2ce40ed812d092a32cc2ea8631018a387497b819c86af16d4291812d16710d5602984e70a0e0cdc2d287790aca1b843a2839106ae4a7441390fb10a655b472f85bf00c20d5449984a10da10d5e19b85a5073e208435786b10d7a389c8cd90fb10a2214cab68e5f0a460a7c31883570c0214440dd8629020a054405d43918aca139c28385a50ef243ec429929d2ada397c0308355126634aa0c1c11b00fa130c3bc8001074a221443d8a8b13160e445448dc71a1621bc326864b06ee107c21081830bf2214c168882116790e461c8837d00020e9403e84c30e6a2ce40ed812d092a0e8c2d7865d01ba29da2d7c87b1516309c00043a390f62a2c3b28a830e8a222206ec16b17a6067406e853500410e461cf873506fa099400083a5131601f408d887b1516130c44285950a162f9213dc5a10a021fdc3dd8d0b0c9a192c42b82cd10a501f61be800107460e9443d8a8b00fa1e3c7e288850f2e1cd4694911903b60e443bc839f0b5e1ce40298c3d13ee55d400b827b1ae60a322d7c3930b2901f603e8495074634a43bc837d0e6a1e3c88c8885025a14042ca407d80020e8c1d2898b06fa21ec5458d2907221de41328735073e1e3c88c8797110a05ec0ed8a8900fa165402987510b5e104c1bb84191aba29dc5a185b1928e005a2d7c87b10da2a2a0e2c1c50c51109660881db10150e8e3c780010a0e0e8c26e8735084a076c88c44258f2e10942bd85650a0e0e4439a839f08d21de42169175002511be0028012884b1cd4397877908490e463bc80010e6a0e4443d83a50e5e000443d83a5084b15941f5ce2707290e461c8878f0ef21cd41cf91190f2e15942bd88510c6218dc299832100424e1c72d43918f1e1de439a839f1a52221488c81db072216543cb83938b421cac2bd87f7061e11ba1c8d11900020e9469487790e6a0df409684950f2e4a74544407d8e56214c12f87f3249e0b3442b400180fa2a6c00083908293224c19691f717920faa000c001084a0df40a4807d15361d2c39a832d07261ec405a457f9b2a1dba286c0170e96211c0ea8325138216b2212c07d15361e3c0a4407d80fa10942864127978e16844c784db1cbe3504436867f0f76049c2f244258b0e00042ca8a750b420ec44c78395084a2a7c31b89cf1cbe350471386ab0cea1e0446544258002165439a8ce50c62323c66f418982d618a203ec149084a00042ca85870e5629d41d8898f06fa09942d08c8f19be30840c481a503a601f44778a9911761ce402684f30f2e489a212c0010b2a161c3958a750762263c1be8265153e16840028e5f1a82136c0d984ff154210941ca89211c4e1e0414e44db931e273c01c8c868293161c0a4888509b60ccc0008595098629d41d8898f06fa099439a839f0afe142e209850a8aff136c286c333191e21ba285c5a10e4a13fc66f8c21039606240d28465061e1fdc3fa877f0efa1eec0c144ff8cfe19f443487f5232e425c48680ae89b700042ca84c30e6a0e5426d8a9f111e3d846df8a9289b70e542c38149110a1494261414982920e460198aa082930e440a443b782d620aa1c8c7350b0e29d41d88d29073e0df4196839118be2a7c21181d903b634841db44238ce618dc4f543b79652130c2c380010b2a34a41cf873506fa0cb453a839118be2a7c00283b11cbe55b44c790fb053a23b46ff8fe5052223741db86a910de0f6c2c88423103206bc39f8ddd1531117e2968190876f263c2c3866d0cfe06444588ea715310e46261858700021654694839f0e6a0df41968a75131e18c40a481cb03b23f9435286ab0cfe16441c88c41153e43ec4288e5f0ef222c46908c3b15310e4639a85871a52076c318837d065a104c22f83910f4e35ec9ae4391953e34344364149873e1cd41be832d240900de33885d48003161c6948c8f0e6a05240ed81d9039600dc442800106660df4029839f0d4a1aa4318859119d22a643a28c3d002e136c91e85190c0231220a4c587006e221400083330292342454c41498b0e34a41be8c8f0e6a052426283910bfa180428541498b0e34a41be8745006e014c1cf81490c0248940478608829300042c38d2906fa00dc199874500a60e7c24a90df0292173428a80f7091a42f470e41f98a661dba01bc5871a520df401b8763073e1cd40fc87a10ef21d6a0fcc76706121d5c1698053065a0a9c0fc88190b5216ac085807327f2076c23240378e6a0df42c38d2906120e7c3ab82d300a60cb415381f914ea4a144ec935f006d0c261698757065a0c2428987d1021500de01b82d300a60cb43ab82a703f24d3c2d4810b27f22a7c1f98005151902063ab832d012216a47648512806f0b4c029832d0eae0a9c0fc87e520aa310423783b727f2076442340018b0e34a41be8735073e0004196875705a6224c0dc8c430102119a000c5871a520e5427f8a9f0c6e1cd401b81db110a0df4273898f14ea342c261876712a201cc24a85390b6e18dc68580c124ca174403080011266001425185d3001a1c4227fc7350b0e34a401b81cb09fe49a454944ff8bea0e5201bc39509fe031401b8ef70929)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34543b940f580a61d1461e81f90b02005c07a8d86860719940ed83028f131cd4207837d06520b8c1cf876700e6076c463865d0607066c181440f881e01f443145159a4a32ea207c735081e223c199805d06fa01f417180010a0e0cdc32f865b0ab2157424a85b70a2a11b46c58df708ad1456339849506520df4029874520621452207c06f1c7907060fc852d221e00840c881c100310b8e171807d10c601742be85610b42103c6d683328ee70adc9e3842d0c460fda3adc53308591cee32290790bb1103e02e82e30e5e1cd2171c2e300ba103c23683950deb35a42b045958aca11bc283440f905e0b8a10ec21d081b094492842e3866601742be80010a0e0ca4171840d0cfe19f44c4805d0a0e15942be85a50b2a1934325840e8b2b017428385650afa169442887810f06397c14e4551805e345c3b785330a6a10b4286c56d002d10362be85610b4215942d28e5f0d4e192c206840f9a820a72206c3010af90dd63dd89ac8603493c6ec89ad10d50b8e2b28e5f0afa046c171867f0cfa493c2e542e38afa046c0efd24f1bb221ac3dc85ca80bb0ca408d8001074a21ec54581df15120c042ca8dc700ba221466f8c2110de193420f842122f6172a02ec30100020e941718a7703be01741be887b00fa0ca439a839f065a0dd42168d87108e005c286825522f22764494437586fa017439a832d060201f4194839f0fa23a9c1ba846503b605e21bac001074a21ec6fe8a8a83f31f6c0fc430986ca1dba180c73506fa0ca403e805d010200041d2874500a60b8c53b887b1516371c1808495025a18042a8886a860300041d28dc710f62a2c0ef8a891316191c2dc410ba49e0a7439d40818216023c04042e380020e9443d8c271515077e1808001074a21ec54581df110a309c545884d05c6246c9278dd922f60fea171c40d00b6103a0efc73500fa31aa02ec001074a21ec5458a8300ba22147e281df09861e845fc41df86fa00041d2887b151601747e28a8306521cd4171830900e6077c09685951aaa21b20efc001074a0dd454482e3061201cc0bd887b151601744428fc503be2a0c180898b092a097c7b887d9249220421bac2e3061201cc00083a510f62a2c02e8fc5118e358432e430980020e9443d8a8b00ba22147e281df1506262c70d8f7102ba21b453b841306ea108470a86f10dea1a6426586b3098a144405384af16bd0b8e1be8001074a21ec545805d1f8a01f439a8327044e0b8c15b8b3314ed017600083a5150601f4194837d0e6a0e7c196805d0e121c6438685950986014c18487670a262d0c40c81db0b5601ca02ec001074a2a0c1be8001074a21ec545830106521cd43f2807d023609943ad84c30e9631ac5448fcf1bb2057422288b7009a017424a87631fba16542468ba080bb110c4af84450c8e4a7416a805d0f1242442e592988eb700041d2887b15160c0439a87e5131601f43ad849518d62a247a58647253a552c7e78dd90f0e1114148840500b91d6e00083a510f62a2c18083290e6a262c03e811b18b22a242118f4b2a963f3c6ec84450ee61d6c3d8928f0f430dd4436477390a21f2432682d10bc91d6e4c58787052205ec2028a7707271dbc9fb83658a5a01ca180c001074a262c43d8a8b0e6a0c043ad839309860d9454187a71f890d963d0875b06020df400083a510f62a2c03e83290e6a1dcc2ca8899110a1eec3dc8364913300041d2837d0e6a0ca403e83010eb61e843b987b10feb3a9c3b7477390f62a2c029812d0c02309c53b87730aa31ec43b8876f056e320403985510a351e861c984c30eb60c0400083a513160df443d8a8b0e6a1e8439f8a830f4f1ef462c8a8910a621546ec87870c9a22c23d0c75b00020e941be887b15160ca44428fc50f761ee43a2859506cb046c2d08dc71bb20d921c9c75b06fa00041d2887b15160e4c3a587391f890e4e180875b00020e944c5837d10f62a2c03e832902361cd41cf87a1110a3f143dd89e500ce23c454486dd0b2a12e4039817b03b60e4c3c087831bb217923d0c07d06fa1d6c3d88001074a21ec5458735073e0cb440c85911b8e3814902475b80020e9443d8a8b0eb621aa3b9c7a502151d6e00083a51b8d0d5e0b88d21099d0c061ab8001074a21ec5458dc7060221aa39dc5170beb37642784357892a00041d2807d0e6a31ac8c98a88830721ac65a86a280fb17d41be8001074a1cd4194818306ae2a2403e84c3073e0cb415385950e4a1de4132885110a655b494e86310c9a1254385848d165203ac2f5470b8d961b4c35882d10f59182620f84210bc917d639a837d0652060c19685f511260ccc1cf8b2903b6402419145f58e6a0df41948183065a23dc5944357865a1e9c44c88f6854f014c3ab928505c20a9a194c0011a5225142834107820e0414385418383060d5c19980010afa493c8bd8dd903060d5c199800100fa130c28383290bea182438bc11b167205ec2e586bd898e1aa2304c183065215842d0857c8beb15f43bc85651bb2493c4eb857d22f60c143bc86d30aca15843bc849b21f611142d2871705210d5e0c18779072a0d5c2d7ce270ac90d5e39a81830e5d0ca60c1873500fa0ca41ca80010a0e0cdc261835724d2125441785b71b1611b21abc18300fa0ca41ca83558afa130c292856486530d5c39a837d000201f4261818306660d542838b39025a) (ReplayFast.packedGroup 6 0x1e4478786448f231f543c8874b24be272c143865d10c519162cc82210faa2a8a0eac0e303aa028a2bcc791175202e43a48e950a5a4dec431883f0c89144e1418221157a1664563801b10662afc356870d2a762ae44cb83730fca144c7b28344889315e422447d58f220d5c3ea865b0bc11f562cb83f507f210fc15b801700e614cc32e83208f4f117c31486458cba01ca110c221158d13be356870d1f9e39ec413869d09e108862cc82210f220d5c43183f90cba196ca8142158c8a0852055c5b70155110645088628157174c05590dc868b0f6c2da84350b9a3ccc41389c709e222cc1a3834504b20c342778441023a1aa23b2c7d52a41117e32d845e8b3316645d487a70b322b1c00d8ab9157a2afc3b2866090c321ac1bccbf90d5a19fc33e886d232a0de417883391165211e4df8d608f4f16645d487a690031e5c3b8876f13d24dec7bf47a790661e9c54747d19eda1f360ef86a48f4f2b1c00d8ab9157a265c7b282678b6a37641334741805a00a4015920b13151a363a0898a8cc3218432e8e3c8c7f404c5b44617856e0b9a2fbc5b70c7e555a2d8d16b1005160e5568077150514fe00d8ab8848f13c4222829d0e02127c66440b78dae13c405b89070a7d07c60f882468adb125c47d455f904e0d4c5c942598b6a253c65e8fb31fd6096229dc5b504cd13ee0b5807289c716dc7c042bf8d1a2e320b2cb39061100ee15f856c803f18ec413401b8036007c0b2803b096e1e5c29d887f10ee1dc201dc165072a2adc01d882f02c9120673f8aac85172fbc6e988c682cb007c00d8a79158e1984551807702ca2adc27d88c682cb2b1c33085b10ce63a94419803a80630cec018401b957a006c418855f003e059400d83951a76363455f41a38b0614da0b2cabd0036315c2af843b003e25ec0d18f65072a0d9c2de85f710620e542de84e702ca209c3568a9928c204143008481173a138a0b2c87b072a0cdc30b828b02ca179a2afc82f0035068e00f801b18ae21ec1ca8abd156e3d9456085bd06ce3e844a78c211d6243dc55f88330346265c0f18a8f023604142af81d280372b1c00f86610036139c3d38a791796358455e82f515460ce420e80150b7a3f6441384cb0d5a2e8c80947a78cc2195c7b28ea51066417ca3e47898a6a0cca3acc86f0826021230bc6311ba6185c15b815107f1130e005847b0eb1006e563828309861e442d88661003e004453c8baf1ac22f2c5e88ab7157a0bd44348f430f12006c1ad835f0316218c3188dd31dde3f7c16188e08f13209419c883327d51da64a790f701fd16c632b85b08cc316c456386571796104c03d45e18a5a0d5c01045a784a21c1a0b2c4e302c914562f5902900410bf63b482bd05f9138e6df88a710c5132683e819082cb417491e8bd300da0592226c8331d490d0e2d385ea85634a0456b84c90d023922023cbcb1611007e00f82b101da18041b78343008e18c46e9821f0bd212a41ca83cf86ce03dc0618151183d0ac615888310687011c6df86570c62166456385bd0d06358430987b10a3a44ca15ac1a914890ac6023865703c7220c54741a187da1f7c5f740478b6248f407788630f221de446385eb091a0dbc417820108761b4c55e401f8f1206846e98dbf0cbe198432b8599003e03b479a804119960adcac383cf008e05dc29b8514803f068400f8dd30f3e17842aa85e920524f1c8dc836e803f007c0d0404197a22f2c563401f9ba619846df85990f3e0ad404382b1011e477432b86310cde007c41984e3091614741a1401f8cae18b46e986611b7e166415881e300820454226801f03910ac66908eb3236214c415880168f13068462b863115823d9486241a18dca231c4318779050616c41ca848d105e0684394cacd1ad22bca2d8c8630f22130a2d3c52d113901066e994f10c1a010439445159a42484a289cf65270913b62aa85e6898716646df413186e600040988862892b06cc93643a791e2186a1aac65f00de48f2199c4a90ff90ca632b923d02d60c842c28890854303bc1c487391abe12e42588073010e094415042e3a506021a126d1b9113a0dc20dec52d0ee904c61cf8089222a16ec1d384dc81eb133c1fa407d83f200bc21685b080bb1ec42be87b30aa211b2000c37d0e6a03d4196807d06520004040875705a6144c12687cc800301742638131072a0ccc6768131072a017439a80f505ee159426383330a0e169403e8329023600041be81bd0e96130cab68d8f21f618245f2413180ba1cd407a813105ee1592098c0f500020ca408d803306661a0c09841e18a6a1dba0dec32d10320bdc2b2832d0a0e36540de806f0b4e11bc196842d1d66348440081e0837b36549d288010edd03d607a805d037a002417183950aca125431e850709da44da171c2e306520df430082c500ba06f4004839501ea0d52207c52d292d06f602e80f50aca15f4433832906fa0b8c029807d0e6a0e7c207860112aa130c370877b0e8a30f40dd88510c6218dc0fc8629037a005a207c05d01ea159428384950b6a191c27685d281eb01f407a88628607345421640f580ba1cd403e80f517320ccc32b86730c6200042de8bcb1d3a104c0098cff06fd03d639a805d0e5e0ccc39a840f06fa0ca4171839f06061cd41be840f0cba01cc19388670f120ca403e82e300a601741cf84c72ab603d437e85150f43)) (q (ReplayFast.packedGroup 6 0xb34380805f04ee1fdc7c884eb004d054600d85a702a200040218681050105462d383e325020544230c67317960f6c45981af06cd05462d3871f07c6045400d80ab0502010c3a08150815719cc055415180360f4c132811b1b7e06845f286730a161d646748b4f1672216c0ed882b02ce11c449f40a7814e18ec7914115822a055c08a815104c32a5c0b2cc27155505460b282bb022a15a44c78a8d148642dc6eb917b088a132c2788ba302a22a4c6478f3321be50b4674825923da1c0431f41518ad2059408a8a8d22f6375c85b84f1088a290c4c7801b057609846df8c8f0ab6195c431923d0ef203bc1b585eb08c212340ce86cb099205444108823201e1be607d80ba8ab7156c2de83670e023fac07d80ff21d21322055c6331bb20c0447280aa8ad305947628115249e2f948bd8dd9083213c44c98a5f148a19e46ed8b611cd616fc2e0856884c33b1469d8f0f1556264c53b8a8d14be291468f915f140245ec927844504c213c2340c5b70c663d7a2b4c2370a5d11766ce882306c6452208ac67902ca045422e84590ad22bd454d8a6d15be2a140498a5288b3006c33084850cba196c03982b719960fe422c94928ad304540b28ec505764dd434085692242099c52746819d8a2a5c5498a751486297406a8211285a278c4bf8a012416208c7a087b68ad33c749ba8adb14fa299452594a1066e28048b7917b0ad20c0222ec165022a0f8c5a7886f08261bc422e868115bd1bc600d83f5199603cc16746819d8a4a041ed886f26ea117456d8a9314fa299452594a10602108419b8a010ad31114130c63b04c104560d0811508f32a6c0d48a528343195c24241158036010c0b282bb0b8e0f8c940886f07b61d643bc811509ce068452183878d0a22ca0d0c301070e391423c818d0352293a0c6c2111f22204c69541658cf205920c4c1f12329056e7b88d431e360cfc20c815a82cb06240d0868100360f1c378818d0c5a0eb43f687b102c906362b484e70c663c1ca40818c8de3006c34083c703120dac07983f508262f2c2d346818312068427386811e0e18b485b83ad1bae45ec3d984cb174619e44ad8a9314ea290c86f8bdb21d247b21bccaab155e29dc55687b306f11a060c4864580360f8c140845d0b4d178e274862902e2005a22ec6330ce63f7c23a80ab10d623941ba4329a2ae339a0d0c1890652068422e862d075a1ec42f8816580360f1c4f3865d282a05922e4caab154e31b4552445d8342006c194818908ba18c44f386730265117622e8bcb0ce637ac23a85b39d3a259a22ecaab154e3d8455241a180360ca41e3818900ae06841b580f30b920fd4209845d0b6625745e5807c8b67116c9fc82a48653062400d83290b4e3c1c2d985e30c6218b41d687e91b0118b633c8e788be30eb43f6886917c9178e0c4801b0652169c64685b38b6619e44ad45b395262a5c53a8a43152203548b145a7890a006c32e865b167201cc15b87a0890b006c431923d064214cc3b5842d07e50ca619482811bd62f2a194c3291eda294c22a8a4886532a1422a8a7a83130ca40c484850cf2195c2d9800102ae34ec099886b07b621bc8bd87450f62218c91e879f0f120fdc52185e303ca09442d38e2f098a419c07f45e382d2322c3d38ea901850fde74e93ab1c150ca60c483f7065116ce00d89e709a90fde00d8d61179621a42f881328653062424284e71a76055c0c6cd6117961ecc43483f7152e16f40c6893e8313006c2d986570652062491e45b3890a2f2c20984d51c2a01ec91e83f307ea0a4c1998166890b191424244c98c761b2a242c555022a055c242865705f912166b08bcb05620bd443483f7152e29d45218a910b7a1da41b343f79d3a0ad217ec5e30393179c814889c82af2a6c287943c822b15542648d61179618b43d8841317de01ec04281530bc6179c91e815723660fdc81481970b66121408a81c905f9132600d865706521322322c01b01a217c61e389e7282a374a2e7c5cf00350436a6a810c8b9f0f247b44383870617522ccca8314ea25b47e286f1177e33a40d987648af32a6c54291bf15f914fe24e8fb3070722d406787ee86bb21340678d8306ba0b4420841058d062b7c6b08bcb1e6632f417a8577035e28aa04fcbc30bee138c19b88271cf61abc1c582130efe0d6c1af8d830da60ff42e78511013e239c4a086811051007e8b78e9d16663c6c1ba81050be2007a110c337057e1c7c8ca924f1cf61abc2658ba30a22404c0829190814f04146ae401b844255e400d80a7044221ec55c8383072a1ae419b853186324652293c67509c21a9218eca350df1085631981ad0ba219bc00a8d6721d2085418e426384c604fc1af43ed91f2209a0d0cbd3043628a2053c221106208841ca853f0b6e0e0c3cb80a70c66174424688950a3a2eaa053c221072a14fc2db83830f2e0d241f1886323d206841f6829b0c621f7c00b82230ba61dbc2988527014e031428e8073124e05ec08d80d911aa238c6f44383844220c455e853f044200cc1ca8ac11dee0e0c0d685b7151e078c7b2857902361a940f98abf030a039c2e54579905e08821c1c221072a006c1c1409f96ae16dc2e8849721ee027c05545138c6611d2110cac7044216643f2801b15720e0c23ac6730b6e3f7c3e282150ba2184c1ed90e708ea225a110c5990036144c11087d50af2) (q (ReplayFast.packedGroup 6 0x47e457a883315fa1ab441385bd04da4cca026c00b14a6009c00d8a85017a4fc44c0905d03e2013471c40bd8036002c01383bf0046294c5428af505e22bf43568827266610ec0058afd15ea1ab4a9d83b12456009c5f285c10b7a07c432b8aaf10c631fc3028779037d002e0058115017a118208ac02700364cc48fc8dbb1e6a2ce491e811529e6071410f87750aa653020e2d4f301be08bc03887750cca14d208ac01b004e36ec91e8b39266247e40f6821b0cb6037c5ac81138f62358205ec71f004e006c00583b9266247e408a8259106625ec85b8dd722f62f942788413042609b407980bd193a3c341ce865d038a044a05ed4f3139202f44fe839c84db03bc1944259822a0f8c38f801b004e002c8fc80c50772286c419897b216e375c8bd84cb09e22e8c109826d01e61e9c3368ce915ba16d412c8f330baa11cc8f6426d8036034413682e2822b009c00d800b266208048fc80c5022a53cc0b282f1155a1f243d987791ac2218c32b8859154d059600d814b88560fca08ac01b2662080450d821b1066045455687b31ac21f243bc8440822b006c21580430de1002e013800b10664b32005c115004e002c181883302360dcc85b8dd722f6059433c8ce902960c7a0b2ca7d137e2b7447c886b02ca2772005c027022a046c1b9801b22f60c0c78790b71bae20cc06884e7025a002c194c6572479002e6b086730f660d9c49f800b06190c0e01382050cf233a44198aac840b0dcc1f1830303e105962f78efc822b009c08a8165149e2a0456d80d51dee08140f88aaa840b03544d3833923020ff442541f1803610ac4c08ccb07e60af4149820482cb045438f8027003605940868f0f0e8207c4215898119960fcc41982bd052608143408846840b05c40b58017167201cc3b7858d08bd07c6086936d277e297c5228a7719ce035422e4165804e0454322883304ca0dcc8bd81650c2a42dc6eb84cb176606240f883b10672466452841f1950625b48ca81f117f1062652583b114f9059601381150e3e45ec322883312f609941b982050cfe0ca485b84cb176605940c4833909de0de452841899f8a2a0c4b6818925e50de619c8f8b01aa46041fe861082cb292c53e8add18fe0592194c379154d081638f917b106621ac4378ce91f8a26fc102860514a20ce406a8e7b0d3a0ca208ac11508c30bc49664115822a0bc43f0903c85e320cc013411597ca04542e38027003620cc06884e7040a0bc46848a5085e342dc8bd8dd7088a181438f8ca51c8a1d044348fc5067231fc38082f10ade02a2178c6cb099220840638fed0df109b632b84a90a6a22742f54213a16e45ec6eb84450e3e358433987b30ab62942102d17b06e620cc5568bf919d20bc433f88b282cb42dc38f8d470d5a2efc5fc953b0c0610744c2877d03cd0456013805f8036260482e804d803626042158e151996374c419923d0bd603442548166804f017c0ab8027152e017c0b240278036045401380350e3e017c08d8205014e45ec109898f151a2a4c54890b71bae12742d084f1088a13cc45b804d0e4209b43338fc68427017c013801b022a00d4053917b040a1c7c08d83a91bb2493c22288b7009a309c10942058036045401380350e3e017c08d80a722f608144c78a8d15262a4485b8dd7093a1684278844509e622dc02687210cce31ec2ec86ab030a1c02102c01b006a45ec08d807b1bb2493c23084f100f218c46138993154e2a947e38b65040a1a72230c71f22f6376492784f1088a132c47288b71766056c0268213954e305c55240a7a0fe006a013c05f00021c7c3a08027014e2a3453a8a931f1642dc6eb917b1cf618941fe82131b69029e01381150236017c0008d3b0e3e1d0442680a71e1e4db49df8a5f14ee46746bc8d83138e557c1aec8270a7e01aa053c05f000234ec013807b04ca1c7c3a0917b249e45bc22284f1099624644728bb302b629dc1ae8aa680f719cc5e58e9d015637aa013c71f00021d0402f8115023645ec03d8f0f151a297c0138a7680f7006c08d800117ca01ec32b871f0e8209941e980a70832142c91e812d1521029e00d83d304ca046c0008be500f6195c38f87410a1648f40968aa480f700048bd871f0e8234ec33983db19d201ec5468dd70b7a392c2658827119e2e8c80985cb184101ee33980a70601017e02f8af5022a006c03d80350792010c8788ad115be0dac100849d018a44e4630407b80be2bd403d85a682a3144c56f407b950a2a6c6b085bd0af237645f086e7106a28aa02fc07b152e054453489a7022a017c1d1841115e609de3d988aa80bf0f8c02f80ab15b5054603d8a97022a169c1f1801b00be02ac140405f8ce6358467487bb0f72376402f407b822a054403d8277000101ee0a883e3022a09dc03d8a75060606841d1841115262a643d9886086074a042304277803647f48788b3929e60c0c1f9407b822a05441f1811b04ee06841d184110e3e1d048bd924f1bb201ec22284f10b3224641ae44119672006c43181f90cb61dcc03943a38746006a1aec3371cf61a74aaf882706ba18ea03dc71f0e8201ea13bc71f0e820f8c08d92811ac202ac9278dd90f66017c03dca65004e29f202fcbcb082619cc5a7801b02361d6403d8b3902f6076c41581670b9611c4610893e804f493c38f884d066e129410889e3088a46740c589190822) (ReplayFast.packedGroup 6 0x35c1ae403780162bec049809f15ca01ac08d8b090e3e2a2c5508337000226ec00d83d30b4e2ad47c580eb15ae014c60185030282271c5818745187a044c09d87790efe1c040fc88cb006e005c6e880c503b2111470e80f721d904ee13f88750fe5044e132830f119a4a141618856806f30644bf86c9006d03ae38f88c3104e271c29f409f80d6002c5848a8b0002006c0d08657278609941e9809f017704b491e409f8cae2a8438f89bb00362b5c2d08863247a1de40bd81db01d6067401192f70936120c0a2406b8236002c5848a8b15420cdc00089bb109a027c5398f0f0422278c1ad818b01762b947b084e31b0601aa05dc00b15162a8419b809f14e6278c000821106b6062c08d89bb0b8e19bc2de900f104e43dc06d86af1071027e0058b090e3e2a2c5508001137602ec57285b7013d02ee00d83d30236002c5458aa1066e0004584866f06ce03dc055812d0c02014c0a681cb1c7502ae2de81f30cde26ec56b82b10b4235a47588c211e8621d48cb88ca8127002c57d8a8b1542296405580bb14e64f0c04981a115c902ee055800b14b22c2457d871f15162a8419b80011376169c55a8c7f01762b9451280d519ce0ff44bf813f018e1b2c24b849f1806140c43e40c781aa0d8c8a740bb80162a2c5848afb0e3e000452c80ab0b4e2ad463f826515420cdc4dd8657295a040420b8415070a02ec0638b0301ca166c38040c78dce17cc64681e68177170406390eb07ca02ea078c6570b4e155417e40ab801601ee52c802783522a82011c5a1066e1c7c28087f7180e47ac42b400b8036002c03d8023004e47e499881cd044608ac06f87ab118e2d6408988a0804f01ec00d8023006a0f2408d800b118e3d34318802725562282013c6731fbe03c41ed86a521ba05f423a81ad0b95008e03d800b004602ac01381510f2e02e49f8813b02d9054601380230016054415781f50cf233a4419858283eb002c011815100f6012400d41518156008c00581510156009c011800b02db1e5c05c883304b1009e011800b0172055c005802301721e5c055807b004e3c3c9df8a5f13262a340a888c70c6205b413b858282db27bc246934482a302e4400925f0dee121a05cc797003612140f688a0804f006c1e9802700931d9c08a40278b4e006c3cb925f0e72009c2d08049118e228411383272ab6506c93f40498e12012414a8ef309e502ae011815f0015008e01180b902a1008e05c8023001602ac339816d03a233a41028582815702e40118f0f001605b40e8867319d22a640558adc83a31e5c39b908313de3e3c3ed84b5095627a429b877482db044c4004023817201ec0058797004620cc09d86731ac233a44df8f2f159d04ee00d87670ea2014c6e286dd0fa612aca46402380161e5c00d807b07a6008c3b3875100a6371436e813b0fa612ac46381db1ae618c45a185bd002e34547af82c0804719cc0058797017221ac3d8876f26f63dfc1448d570402008c7e240b9801602e40b6800b0f2e35845e587b110d2104c3b889e91efe12dc46380850c623c3c66f8aa482db0134005407b8016006c03d816d266208ac08a81d10016006c03d816d23f2031477b820682db074403d800b042605b49f882af03e905b60b6821300f60a6c005421383a2294c542800b1eda081e05c8ade83a301ec005801b02da074410391f926620ee407982230456084c4508833004218a42c28429134210cca9b42af803626040b2816b02e22f5c43188a10c460abc159801702e6135c5c741f5803626040b2816b13d22f5c36f8833090d07460b6807b00161ae410981f10536043478793bf14ee291452f80d50e5a24dc0e884e703ea160c3d9873b118e18c42ec8b5718ca11dc1de41f58f2e1cdc4f78f8f091a0804a8e910a83a3297c3968a7701aa264c35c884d10022a943d881f50b42140439d81d1232e1e3214dc1f110660a6c3a88f8f044e045214dc79704b3231c450865d0cb60a249bd84bb0ede525c9f7858d19b60b2a109c00b00f620cc0b686b90b7a35843d98215137d05b6005815f00161e5c0268f4d00f602f44f481130ee102f600d8f7f096e20cc068407b817a01ec783413d81aa04f464140bd80f6002c05cc04d1e9a4fc40d08113051501ee05e800b118e01ec047c8a104560a6a03dc00b017a231c3188797011e19cc5e5886b19d2337c20987b101ea02e403d94270e6e2a4205ec08f017a3c3c005801b0f2e05b446388a10c5a07b63b985330cd104f646382010c6204f47bf41bf890a1974208416d8016023c05e8f0f0ce621ac3d88801210631f405589be811f002c7a680bd00162f94209808f02bf195c463408f8f2e0f7c00d8d610f621dc43b789e91efe3d1c25c85370c3605b4047815e817b002c02680bd037e169c2f8862c837f19cc2de8ce92a1d02f63cb88f1017a045645088c6817b1e5c3398d610b7a1ec43b7851d1dc2184a026c79700360b6c1d380d0804f2b3c5488f711549008e00080231a760cdc63e85a68047002c1ad835f0316231c31888a11ac219cc63e87d1137d002e02681150036002c013804d0782008c57a89af06e6213454280bd057629b49f88f0f12ae084440d850f03960f6c437902d17e622cc14c8f73086902f6005801b004e01341e0802315ea20cc57e86ad104e4ccc2de80d1025a0ca2026c00b004e013400d83b90046)))) (q (q (ReplayFast.packedGroup 6 0x240248507012a161c026801b08ae0bdc2be860b034216f492787610d5e1ac48bd81071ab9012600d804900ea012403d8523009a006c00482f70afa02b422a85611aea0744236404980f6148c28380950b0e115c02483950b6e20bc8df846c809301ec22b8523009a16ec04a85870036002417b857d098e182c4c684dd01560e8c2088048815716d4055409f8ffe2d8a042c09f15f501ee042807a812b006c17b8094815b002c02680b90c150256418800b001215f441980ac809b0134042c2f70035013600d800b009a1cbc004404d8016013429180850d7215f400d884d0f2e131c04a846d0e7220cc6ab8dc50b0e173489080f709ba04e42b086eb08aa169a04ac0850036002c2638797009a148c04a85870b9a448466680f709ba15843a88dc502721b7204ac867010a0134005857d1aea0a6a026c04d010b002c04a808510620022042c00b0afa0214056c46d0f66131c43540958016161c22b808508da1ab400d80ad00120e5404a85bd1b4a004a05dce9d002502b6433800b010a11b42be84c71aea169c37e4085906602143a2800b0b0e006c4178009015a02ec1e9805306aa18040968b3900e616044dc87050a3102ee00d84dd0202357432b81a102623c6c00940ad905e002c0048587098e148c2da80ad0157002c3198e9d1ebe004a042c00b0b0e20bc00480ab017602140d08390810b002c2be85610b4202ec927917b184e004c5e586bd0826069438b80848177002c2be85610a461154056c5a7072102ae417800b0b0e002426e810101560d9c07840ab80161734291409f952e2074555404988da1ecc345400b80f6027c00d800b111e339417d8395009219940cc85cf0b1e219c601805500da066c8fc8b990ef218c43cb882f05761144055882327760804056900b0d9a1ca2055c58f07da1744246900b0cde281a04fc01b001601ec17d8b99078e027c2278072813f006c005807b19ca0f1c8b2407b801601ec049c075003501ee0058831001621ec0498af515360cdc03d8afd0d5a002c00d886724d2300c4134093809201ec21d800b12f6000400d887b072a219c60180951a760fb40498319104d024e7b6863309c60334049809f1531024e31981ad1eda557c2938c390b96232c07383fd155901ee417800a8093002c01bd2690035002e00d800b006e012403d8ae5012647e499880c504563bdc08a4093809200dc049808f118d029e1e481db01d2053a049c00b012629cc55083a900f62c243968ae500921ae401b801b0b6e18cc77b85d1091a029c581823f1f2e3dfc36e8201090e09cc13880350626296444f811f0192048c1c2911b0d560d042cf8710814f2b942db86b90dce0852049c049003639b401b407b80923d3401b4049803600dc005804923f2031403d8ae5106603943bc885880f7006c99891f91e6a03bc59c923d1ba6286c16c807985ba017e68a89088093002c5848afb0e3e00dc550805f14e60ea40248ae500f22c0c07286ad047e1de450c88630fd618c413882010d92150a03cc00b003600dc03c803514b2139c373807b00922b9457d8aa100be29cc1d48b09137606fc55a8c030a060cfc890810116ce271c44f8677232243b426586b71746083c8098f4080f301ec005804915ca2bec550805f14e60ea4584871f006e26ec00d847d15ae1c842d081bf0f862ad452c833f00f218c463d85d90d561df42708185119501ee005804915ca2bec01b801b1ec22b5c01a807a8093002c57d8b090e3e00dc024865710c61de4136880f06dd017e005801b006e017c049801b078e5054450409393ce024a02fc03700360f1c005804909f22b92024c00b154201240538036809306a452c40378016012402f93c303e2017c024800b278605944f48a8b003600dc0558ae50b6e18cc7b685d114b2123440d86e303b62f5a055c05f0092002c9e1816513d202f401b405f806e012402f815f0535017e0058a8b006e017c56b8751009a2b942db863318ca222452c405f8016012441989f4809300dc005801b0f2e01249e180b910c618c402f8ae50b6e17442468f7f0ae227a42a98d150cca10b48db405f80162c240008a8b009229cc01b93c301721cb402f811b15420cdc4dd828b01561ec403388ab1605012602f80370f2e002c00d804d15ca02ec02487970172002c0268b0915ae497c39c88c70c62228432e8cdf051219b49bd8c51164a0b2c9f78cda817716dc31985d1091a355c36e8b030ea201ae6b48ad680bf00dc3cb800b15422a2c00d8a59027a2b940af804d27860f7c4638dd30cbe0adc3348d15085a14dc1bf8f471bde0b74232403780162c2457d806b15ca00dc02f811b151626ec4198c03160603943bc8e37013f1c7c2698d470d5a271c7898b570ba2412c24b867b10b901ae02f80370016006c035865703e24f0c41980bb01a101ae005801b00be00dc1b380f700d64f0c215816525a23854419825c80d7006c41980d1025a180491e8b230c62072c61c405f80162a2c52c805f15ca3db41d8803716122bec4dd81f10222031c41980e480bf002c01b8afb1612017c9e1811100d6195c4198093991a0392035ca8b14b20ec438f89bb04ca0bac2de8685002a0d9c4198b030d5a48ac5d384d1034d00de0058b0915f61c7c5458aa1066e00044dd884d0126046c04f8ae5006e29cc787821113c61c8c1ad8d831af2) (ReplayFast.packedGroup 6 0x161c2da8337104e1fbc35f8d82818313c41ba8bf121a1024e00580ab08ae159404a857d0a46141c2d2825f0ef6214493285a3012620f41c140ab8016025405580c115c638cc1ca8637028d030600580950156031c4d38af9265a2a0457a8af3018249945ab885504be0d4414f80d1072a111a068c5b70639031e04a80ab01fe031c06883950b6e18f421d90f712f643ec46840d18016086400740c78016025407f80ab08762c1c58086ad1a8e031c9e08f1321ee209c19e87b701c9031e0058b07136e10ec083839501cd02ae37380ab14fa03ac00580ab15c62b6c53e809515be2ae4315899f1a16192c31b864d072a001457290fb019645ec14e828110662a4c03a85f4815702540558a8100162be49968af524ca350412f80c7105e2bea063d17b1fbe035c8d540ab8086034404a80ff018e0e5405540c78c7a342c4d786891ded02ae068809501fe02ac063830481a3025407f80d1074a03c2068c00b012a189c58389b701fe041c1ca80d0820f39ec2db86331dee17dc27181ad16ae1744468883b092e3d0487e851107fa239c4a0882881a3025407f80c70272034207fc00b15123e9c54240eb874a3ed2073c00b087625ec7c68b07161e2c04979886d180221ac3568d471d9606cc2ba82470eca3e2c45940d7a49e20cc54b40d1812a0c1405580f0818f025427386e71066031c05590fb0c5e044442240c780162f745838b0f153e145c11040958066034404a846d0012031c00083730a46141c0058565098e16d47e78f9910de0f6c07f40d18086031e04a85230016159422b8507018e191c06885b5253a1b1c2e840d181a2115a063c0c70a0d033e2639120810320cc06b8080818f115c419858700160cdc0988564812b002c04a8a7d15c6001455380c7019e0042063c09515b6031c56487e500662b9455c800b15c629f487d8e5f133e55b414e8963121e0a7c0028aa70e4a0a0453294a1214a3df4872804b0bca00c411d8fdf06b6213c67a409580161f940738095134e2be454083b11182041c37f409581ce031c00080eb10660252075c00b00662a244c58a8b14f6191c392849d1fbe31ec2ec88550f0e3bbc0c588b11f09039e00580c70fca039c4d38af9265a2a045668f99157a2aac932885510a200cc203877911ae2bec24c92991fbe3bbc23a85d906ae03544c085cb106a2a5a073c0330016031c073813f027a03ac104849d0e8202ac5878b010d5a3b2c2af8825118613bc3248fde827f006c0558725156d04f606380e70fca04ec00280ab0e4a191c56b8aa510a211d408a40aba1f604443a080aa8223208c088413b801620cc54f813980162c3c6ec89b7264214ea073c00b00662a244c58a8b14f6191c94e849d16ca3f7c3c3878510aa20942ec8eef031622c414e8a8309e245ac50540c78016031c00880e714fa2b8c4ab8281025b001455340e7818e00440738a8112ae0ec43ab832d149e035c0838afb112606e40a4410780161db457c40e78066031c00080e71066041c06380e7025a04c63238cf0825b191c1a68d9c820f002c1b98b0f16021c3435693212782145c4378efd1d9603fe21a88b2818f03fc56d84e70fca00cc5728ab900162b8c53e8e5f2ada267c87d829d121e0a7c5d988bb05220014553828114ca52843938f7d214a0c5c027827114021fbc36780c7001a15bc19b824b1f9e22c433f880481ff002c3f280e701fe269c57c932d24ca215442884071cc2235a07fc0e709ce03fc075c7e50066002c07590fb24ca041c5d6811101561c346678b03253a55b47ef8eef229e091406a811f91961aaa083c00b24ca43ec411882506760cf404987b70e1a333c2e840eb801626dc5878b010e1a1ab473d8ecb01d613bc413922b0cfe42b47ef8671205a192414840eb8e1a03aa07fc03301ce041c07f90fb232a044641086b1022104563bc81138f8e154207fc107175a1b9c07384e700162c3c99093c100ca18741ed90f7104e099c28b843508fe03fc18f41118d5e0d84131410781ce209419b833b067a03c487d92650f6e174441994aa81e3002c84e40eb80162f7419b88251046024c587932110de145c1a240e780162a240198219151503961a586ce81af0cb41e982a681a3002c2da846d0d5a1594049ce7b104e43ec9328092819f0a044ab40cd8b7e1704063c061052224cc27e84a11d5502f6386954b2a7643ec41390f7086a0cdc19e86d7116217ec188830d04220ebc34b40bb8c7a0f9c46040b982d62ca41ab40ad90a218c401b4095841202b405c86ad041225ec04a85b521ed02e64d58acf0b6a12749328b651f66193c067855f0fde226a056c00b27822b545a88b010d5a157a055ce7b012b43ec9329491052219c44138093867a1edc1a986ce811f17fc1c5407b886a0e3a03ac835047a2972026c5b51cc2145c21a829d09e220d454740498d1a2302021c833000100de0c885351295006e562800b8036013462c800b098e012402680370036316400580090086004c04a8e9d0b0d0136024804d118e023c026809300ea002404a85870ce601ec05d404d80ea131c04a807500361cbc37e8049009a006c03d8661090a116442d88a10cba0f24878821f038a0daa03dc07500361cbc00486810a4501d600d82f70015012600d807b009201d4447860680eb012403d804d001201d43cb815f0ce61d64305407580f6)) (q (ReplayFast.packedGroup 6 0x397c55a84f700162c3c57d90fb0e4a26ec5848a730422458416b8911158e429406e94e280a3003458484e709ee002c00689bb15f62c24587804f0156024c2e38a7305e64f0c10890fb1cbe458414f88d31a560454091400d801a2af40068051158104760fc83c280a3002c08e800d009e02ac049873f00a2159c09f88330f8e05043bc868d027a2ada0a0c57f102904fe098813f16521964190816b052d04fe3c487c708c60e4c2678d170cb218a46458230826319e4226411d801a047455e41238ace044a08ec00d1582002c006809301561b9c2e3856700a2044c0548851132e192c08841138ef21f1c3b8876f01021cf46ca8d6c81031dc41ff881705f20cba028c00b158a003602780ab001a01440058af510662a5c57c89a70dce19e49038ca5023a214c6ec8d8f080e21445f288351456192c098860880a3003402780ab022601444d7850f194a363c87d956d10de0f6c14888331536376430484450aee376a028c8330d1a001487d811d10a61024ab6829100a204fc0888a9080a3001408e8853081220cc346829104ca139c0408051024604fe6ec88350bca111433e886b026315dc8834123991e290c43783db20461d4a08ec833065a1cfc3bc81150a9e07e46bf86791a762a342d68ca517ca02041fb41138016013c0068b07001620cc54f873f01264c8474e8ab310d61ec406d80dd82262ca432c81db01b9036e0058a9f14ae1f8c6f38dda801b024c02780ab0b8e003457a8a691e1e2aac08a81230e62002c57c89a70cf232944298407081221441ed864b02620a441ea88710b82236c49b80db100a2fcc2bb811d0bf9048e0058af915ea04542e388510c9619344298407134e0f5446d82d712220a4433c83db062e04c443885c1040624dc06d90a502462fcc4be8804826310d45f091aa801b002c02780ab0dce024c2e3800d05762c1c4d7940714da084487d956d1cbe3df414882d7053e24e448888d304764294222867d10d61ec42a88779026234aa07fd4131a550036787804f01561b9c04985c701fe003405487250e8204f6ab681108263012c2f241118e4a214c428818f21f60a4414f8679129e00c408886cd0a7a0d7a088cca517ca0bd4105887103f610d43a940a990a621440c790fb02221c9c4c380a92ada0a4449a81310da2208435791ec8263082c35f834f10e2209a088c74110a621440c790fb01521b4c365820b069e2084357956d17ca329421a887d05ea1d4a054c18f0a920a7c33c88d321d202a2006d0fb0dce024c2e387790f0a1f1c2a8936d0cf2297c5d78d8f194a0f6c39382d7053e240c488896911a6429411d87c1001a17945f98123183103fe0058f0f009e1b9c990886b07b603fc3eb8821086a2f8451540ff80161ec407f4107801621ac3d88a7106361b9c04985c7020e1f5c0c688210d5e24ac49a91ec820f002c07fcab30ef21542072c67301fd013e02780e509ee2c2207fce270c6e1de40c140e58dce031e2de86831ac22f8421a83db145501d6261893e809f02ac0278afb00ea002c7138af880eb002c57c877915ea1f1c3b7851d1cba269c37386370ce635844bb8bcb0c320f6c46b81ab0b2628aa027c00b0156024c03a8b0f05e6389c0058b0f14e62c243e387790ede14748b090fb1376397414e88b905ae244414882110b8e4294063804f14021fbc05940c7a2c243ec72e83d511d20a7c002821121ca012c018800313c60d6c3aa884f1bd101d603a8e27001601d4055831b14e2387c3eb86d31042208c24689e3018a002c37380930ce620cc54f84a5192a1f1203ac0ab0dce024c2e380c710661d0407287870f0a397403a829d01fe297425284f10c6e3bba07fc7871cba1e1416b8911062e0a7c4698903053a08440068271233a129411b884f09e21d5434387c481cb002c3a086e71c3e2a7c19b84a51e1e0a64339854b0a9a41443e240c780160c6c39386bb0f0a261c059400d84223df418b82710496003400186b112fa106a055c00b0dce024c2e38a8913162a04545883314ea02ac13280c70183342c3bd8853031e493c38f827b0c96376407f80c105a2391469540c7815620cc54580c714f22a1439f826514ea2a0419680e50e4a2a1453d808114821b9c6ec8dc71bb632941ed80eb8aee28aa072c00b150a29d4540898b15121b9c072885110a618c40c7864b1bb203fc16182d11a0e1b3453b88230f8e153c8b5855100e6200c0b58321082645c2063ca8514f203ac00580c7151103fe14e881111fe0cfc20c8d4322d61a4412440eb801602ac196873f106629d45458a8113162a243bc87851afe16441cb867310aa3a7435380e7830e1f62055c83314ea2a0404985c70156002c5448d0b14b61dec429818f13162a2c92787270c9645ec6ec8f0f0996204446982d11f5634aa055ca79001602ac5428a8114b61c9c4198a751516262c54486e701ca21444298631031e3c3c53b864b1bb220441688f7d10061f1c2098551165205ac8b8832081cb2a1453a86e70ef21f1c2a88a771a76035e20c916f0b6102ae0058a890156031e1cb88508157002c5408a8b13162a243c280ab10aa3c3c3ec86731b1d02ae0058396812b16f45e58d61086a370417a8a2a81270254055845701261b842be800b0aca148c92083948127010c04a80ab0126148c28384570afa002c2b285a524ca43ec12f82911066) (q (ReplayFast.packedGroup 6 0x1b84263800902da15f487d85a52ada397c14e8301046501d600184c70012115c0b68075047a004c11d816d0ef204543e386370b7a10e43b7423d80123a74119c8330b0d01d6283816d08da01d4119823b90a2389c3188062846705b43c287870b4a397c14882330b0e05747e78dd9088908ce72f842b00630f8c0188148846311bc0b640318ce63f3c1ed80308017002c2d742218016183a10ac00b0c39084e005885e8423002c3ae420f80160c920c9c00b0325082e0058490840f002c8f8400f8016003a102c00b1f19056600581588407002c2f641fb8016124a0fbc00b12dd07d6005869283e7002c5a841f180164f020f3c00b1a0107460058c48828f002c0a340cb8016032a0e6c00b13f1072e0058626838b002c9f441bf80164c820ddc00b1b4106e60058db88357002c9dc41a780164f920d2c00b199d06860059342833f002c18d4065801601920cec00b1cf9066600589b6831b002c2bd41858016159a0bec00b153d05b6005856482cb002c544415f8016295a0a8c00b15c5053e0058b06827b002c580412b80162c3a091c00b15a90446005866a819b002c3d740bd80162be2055c00b14e102a60058ab2806319cc43787850f0e18dc0308031128613c46ec81ab029e05fa03ac00b0b2900c63c389308007002c0018af900622bd403a839500a2269c5408d411cba0f5447480050c6e01de1b38c391e22307a03ac003001a00c42238af2806300cc018403d807a209a031c0b9029200fe3ad80208063002c0018af915f61f9454089a70cf20014555886f082605242de803e800f02e44c04003801600340018395000e2c0431b8d0b00662bf2003c00b000e1ab4001887b072a16f403b8826800f1c34006800712f6000c43d83950e1a39743568daf000a55b4292829f05ae242c41880a9153620943aa820b0486386c1c081f705ea0ab2003c0330007002c00680930b8e000c007843b1e5a25ec0038b0115fa55b487d8e5f0ef619e41ed8111012e2084066400780160034001800f0126171c79694450016003c21d86ad12f63d2c87d8e5f0ff602f442480cc800700340018abf00060034386897b158e29e40058ac50e1a1ab4a9d87e51b5e3d2c72f812b0ff5000e006809300ea02ac38686ad12f636bc0918005027a2ad472f956d05ae25a4148829f0e1a1ab43f285c7006216f406688710172000c4c08007154100c64138ba700c600c209ec70d0d5a36bc006897b1e9654ec72f87fb0cfe42b443781af0279053e2e186370a3e18620a4c0b907e9051632a87930bc104fe31b817e827b1f943548ddd0489048e03a80ab0e1a00344bd87e501fe2a2a083c66d059503fe38686ad2a763d2c6d78dc71b1e1fec06ec061215a21244a49214815f14cc16540ab80ea003458180930b8e00343f28a83135619e46c7956d21f60f6c14f829111a6025c41088250b7e21c4105800306b602ac392880509423bbc42786d0815720946c790fb2ada0a44438820b06b6208416b896907b60334088823b109e1d0a04bc435207d01d6005800d15122c040058b0f0e1a3b2c356953b136e1f945f280ab0b7a16fc2e08075156602e44c08a9f1bb2025c7358dcc80eb002c3868ecb0d5a54ec4db8dd70c0a14bc10587c90d9e152c03a40ab8d5a209c87b833d00162c3c4db840b086a1b5a054c5790ef63a4203bc3371aa501d600589b70886132c4af803124561e2a027c3871795008e4128347086a1b5c22184f11c96250c4f0852e801b20bc006802300161f940074023801a1f9405580930046013c03a826500ee269c0548679194a1f9c6c7883310a23504317864b053a0c02054c9a7000a350472f8aab22f603fc56685a11b2203744288ca10c96215a03bc09301560034027807504ca1c7c3bd8d0b09123504429840900ee55b413d82d7053a244441980af15221fdc34d830080ef1dec42984091a821c7c13285c709ce55b416b829f053a0a4448888d3015e34ac3fb87f304161a6c1ba886f035e21c42fc4075809e008c00680ab0126176c03b8d41015229a45558e5f22f603fc56685a11e520374428864b00ea46aa06ec7790f02037207fc7890cf221bc5a7841302e60fd206ed1ab033e0472054c0ab001a013c2ed8d410126171c3bd956d238e214c204829f053a234c05480ff04f614044f983750cfe00e2054c0930dce171c27380a880eb168433f94f4809f002c0498023001a1f9405585c715f2189c027826500ea2b54699800b22f626dc33c8eb11b0230841ed894f215a01fc22284cb12221c0401887f7046602ba03ac00b0e8a1e249908be510d6104c3d88833158a036c9f285510c02014c1e98b4f192e06ec4a5404f8016003457c80230fca189c04980ab0b8e29c40278ad51a663ca4005917b136e19e47588d81184242b41fd8445129a1c048388652809f002c0118af909ce3c3c0558679020e2b12011c00d0dce008c29289a70c6e19cc66f8d610f761ee43ee80748047002c00680ab136e2be46b092810ce61eec027826501ba2b5466f8c210c7218d485684450e0220cc0118a9e81bb002c37384e710662a7c6138074809f002c4db8f0f01ba013c56a40dd8dce139c03acbcb0ce616f403a801480a31e043208850809f1a0c4a785bd0d0635845e590f7092a0f6c6ae837510f222ca006c00b0156024c027800d161e2c240288ad7000a) (ReplayFast.packedGroup 6 0x24e418809280a7014c09e80a9067219bc2de88271f421ab409180bd063225540a840538062035412a875100a625545d2810281ab001470b8aaa812700c40078df100ca03541f180930062003c1b9811b084632943d88be501360bd4140864713e103ee10c828081ab024c018800f06e6046c06a895501c10356002827b1559024e018800f06e6046c0498065000a099c99f8679194a2d3c4f587b1130218c40b881730a6a067424581910b12139204dc42b07e60adc04d8799016b195425c852d1d5e158a04dc4fb13010196018804d801e010e10281bf10d500c60268043006600c40048507009a11b4000828302da00140098373000e16f409f4031809a0e7c3f280110062262c5458a831b8e0194540809b021a2904196874b016a015c53d82a5099a1c644248ddd046a21bc07d86f307b6201a05ac04d00622a0c04d87e515160194540810d0e960f440b282190311026e6e38a8b009a00041b9811b0136042453d409b8fca2a2c0328a810e920f5c120406582ca262c07f4031809a00440008373076200c40328a5914a219e404d81091491026e33c804d0762057c4ab874b065a1e3c6b2818303110196026839f000200444ab803100ca026c2e280d50f1e1d2c196842b016a348408781d91b0a053413e86de81ab00c4032804d000200444ab809b026101960268001002200c44ab874b01361f9406a812b15ca07f403240d58f1e255c3a5832d1762014c16987670136084c09e815102c20f8c0a0863301a905860a8824f0fca029428981608427255c04d89570e961f94070828103fb08c40a0c1411fb905860de91b900e614d4a46828c81c300140f6409b8ec609243a5832d0f1e3f7448e86df013612e4a4680e1044e0a1c13782c102c234840fe8274806301344ab83b100220004049827f04ee29640af8a511306293c33c86ad0e1a21bc4ff84130426363c018427f84fe04ac5818ad7000a35a40038ab484ff0ec41b9827f051306fc09e8109024509fe3f2800504fe2ab45678095000d09fe1b9827f04f719e455281099092042213bc757078909d63c78d21103109768488dd70ff50136019804c84ab00142404103820629f2125d27b0ac108c631e85b70ba600a434441f79e5605f20eac13d24f6048a032c0650255052612a875e828312d42558981029605ac25f817282631d2c3c789791fb904b638d871914c5026e3a58dc480cb001455a404d809a026c141404d83aa026c5638065013604b400d8a790262397c41995110d1a191c9ef804c82634ebc53c8647020504b603284f70466019404d81490261026e3f2812d0256050404d817f8a2605420a0c23300ca026c0a0817e81370194119817f0466019c196809a825b04b40eac23302fe01920d0c6370ce621ac1ed8fdf1dde28aa0bfc0e313d23e6a096c065025a13dc119832d0e6603940a0c7c70f1e15440ea8f9a825b0cb4032823300ce026e39987c704b90196119814100ca3c3c04d80090a46004c3c7816d0c8e04b419181f7194904b62db867319ad03561b980070b6e05fa04dc09b158e0504096809b80ca050411986b901362b9409589bb03ce2a2c9e1926504f6214204dc14100ca3c3c04d823301aa06840b2813d015606643f2878f04ee144c0be83372792104c125815d8f6222aa06ac14100ca3c3c04d82330d721f94323929d17aa03540ae85b90cda19cc122415d8c8e215416a8bd50d72397c11840d58c8e215494e82d51dde3f7c5ea8f0f14be432c53b871b1cbe235c2a592990ba2176441080d506b226c42e5409b8fca29f40a8899f15ba2a9c532871b1cbe3f3c1448a931a4e0574252820d13221114148809b11d6192c13a8851253204840e9428986e609fe133800683ef104c3d8824a8307191c0c14065828208cc35c806515ca04ac4dd81e715163e6455a8ac724ca07dc13dc85505aa08c63f288d70a8e152c35185d10cda16dc122406582820194096cab90432006a081c12d02a101960a0823105020cb4119874b04f62f743f2878f0a2609fc09e81bf00ca05f45f283db06f6040a13fc647048e060a13dc14104620a0413bc7e50a26001a125c0b91a5a1dc43b781e1057a14cc28642478cda091605c82cb0a662242118c14103da08c4120ca7d04320592118c339000a04f40df8c4f02a107b65538219015105060a082330a0e07b478780130012131c3c7886b048a21ba0f6c2830462091c26a414183da2b1c0f681411e1e08cc5518149830a09043d8886b10da19cc209814883db050411981ed160629cc12593c284e702cc713424b93761e3c6b28ad71ad20fbc0038aa083db0504787823304da1e3c1258063028a07b4138c65900e509b633c8993155a297c43783db181a1e3c6b28aa510920fbc45942678ce618dc5e583db13e1092e339878f179621ac122c4130f6203d20a0c24b048a08cc26a81850e961e3c7ee86df0282371448e84b9044e34840398c8b02c1098e65287b1048109763c780b4848b091426a42598cb21954039424b84661d2c1e84245848a08ca124c42b077e1d2c2128dc5123a523407080c30dba059c25c8286848f1d2c3c78fdd1b8a247425c828702ce2602122c32d0e961e3c7ee8dc5123a12e460482871916058469080b4847b4fdc17642338006115c03a82330afa05b42928394846700cc03ac0030506000c283845700ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc9f98b291b1e16e46eb864b23560b0c184400d809200345818103006226ac3ee80c6806300041dc8dd71a0e3b1c4d58679194a4244ab68be507b60a44502841301fa025c2bb8afd10e217f459481e501ee01941ce808b1fcd003600180490d5a1c344bd8daf001a01e46018ae51fd6209ca48908f068e0a443db8ba701f224f44208031189901e6006870d12f61ab400083b91d8e003c594956d04e60194045933100e63cd4a79807880cb000432a8064801b1c344bd800d0091024e209843310de19b4274404986e64cfc5568ab50fca1ab43868f4b1b5e552ca9d804880cb14b41264049932619e45f28d8f01ba22ca01ec00322961b1489b40318b6e18f489b8feb0192034a015c6371189004655f8997157a2a8c563800d8e1a0016683825c80070d24000c0010506000453c803d000200440188ac100560014547800d158e20bc001402b8002000c0188ac1132e0e544198ac701fe2a3a002c83300070004141800101261cd4002887b072a00c400d8abf1582265c547833700a2394c6a0829f0006034455c4003800a21ec000801b00622b040498735157e350454783371ca60e5451a8051132e000c35c85bd0056019455b8a610092255452340939062001201ec00100350016018800f000200c49ff4001800a00044198005000220c401e40479a120022002c047105e08cc35c800508da011c1ca80310afa141c0498d69098e148c2db816d0b4a466caaf8e270f021e0c030893321d2128a049c233000a011c1ca8093013613740d488310b0d026e0028047072a11b46b485610136180425b904116f6088488c80710aa6073a04dc39502da0b6c3bc8e268127011c1ca800502da18dc36140758d0616f402ecb6109b9011e002816d008e148c323803d006200242be8507098e20cc2c380cf24ca1f32023c00500123294002809b006215f403a803d00ce158400484c70c1620cc2c380470aaa337c0b686310c6e0174049879b02a62f4a04dc00500123294002803100ea00f426380091066161c74e801300ce15842be821d008e155466f809382da18c431b85e71fd201746459118808f001401880091d3a004c2be8cdf02da18c431b805d2232076c1db403d800a00c4370403994a6011c2de86830d0a254c5f083db116500a652989531535003619b8e531a8200a492784a50135001601c803d01260004006800502fa00c40a781650332003c0df8dd922f6493c43584cb0f622e8c06a81231842253c75881df023604045b080db0b821ce418a80aa81ab1b9c273806702a208548098844800b001401cc82f00790016002809300010016018800f007a0034002898b150a371c6c783db043229f40338a7b0e56308485680fd0f06214c1668ca0800b00f4002809300624dd4006800f0dce035403380eb1a8245ec01c80ff191e2a441ed869e81d700c454d8a530a1e0cdc8b584a51bb603ac43540d58062003c07d8f068073292433c8038800b00c401e800f0236001404980310052003406a80670dda042407f810c81ab035407dc0ff01c308645494093906600f2002c031007a003c419802902360384132800501fe2a443958092800b00c4007811b007a0034002883315360354557850f1bb2095c2828631043a34da070c031007a0034007806701f6038207fd24f094a03fa086ca5d1522168426d81271e5206cc07f410980622a6c5368e5f066e08346ec916b0bca192c1168eef0b9503fe6a08e5f01fb45ec27890930539026e940805111c1024e54885a109b613fc0934065847e22ac41387b510ca0e12015ca35115100a6014802b163d012619b829d0e26024c04d403d809203f40be803d02be01940d4839481370b5c14f88fd013503f6418804900c9026e10b8a010a21024e1218e1b070a03f42904049812621cc1ca80490c6e026c34680051cbe3504713878107aa23a403b409b81260e5401e8049006211e2049c031001e37c4018800f007a0124694868d1cbe024c6a0917b1a122a645288679249e3764457864b1409024e018868d15fa2a6c529850f1f9e0cdc0808dd916c209a445f8384809320c4018800f009237c2029c21915bd0126018803d0fc200c40078049006200141b98267000634245568ca504321ec404d89be8093000c1b9803d00620014557850f17ca0f6c435821913e226044df8631115900f602480530332059409e80ab12ae024c0be8337047e4f241c281af00ca0e542de8b9f0079024e4188031009a014e02480530236024c4398109072a18dc07f41098236024c1ca863706fa000c35c8031135e2a6c5368337041a2144729850f0d46151c46b40938062003c0188df106fa024c6848a9914d60cdc9278e53041a37648bd90931409024e1be803115fa26bc54d8a6d0e360cdc11f93c9041a394c210841f0d32172c278822d0539014e41880490062003c02989571be1014e018800f00a6046c04980d51a12040e10c8adc81ab00c40dd850f13d5024e08d8423000632943d8809a80a700c4007804927e2342486540498126000400186b901aa0e544398049027a05f419b8053020614c41404103872a25540c940d18c7a2d5c068404981aa21cc1ca8093023618dc02480ff8d1a39744bb866f14620d9a024c0d5072a03fc04980010006046c0188afd00920a0412b82c50e0503fe06a887300a7014c1ca40d589aa) (ReplayFast.packedGroup 6 0x5a60468aa282cb4e6400a808d158104c60638b08824f1dec52781a9152d0236046809f905e0032046c00102ca02343bc8015001a04c43cd879929822144419800f0356049c04f41318002059400a80b3006a04c20b2c001002a00340338833006a050209bcae5026e2a9a0abcfeb068e1eda0a0c00f0046055c38f8260811b050400a808d022f4dd40a640fd954e337482c408d800202cc0068141002a03f439b8e6d13de1b7c1ee84b50956088c03981691b6e030c08b81c3036e0234957818d08d503f600a814101fa02cc0984163844a0ba2098c0cb0262027a07ec001016600340a0801500ce058404582bb0047003c0ab937502c62144429818f01fa291433c8a8d155655b45b08821004503f69ba8ff1216e375c07e416399ba1dec903416180e219540e04105820a2c220a6c02b001d0506000800d106600d209bc7dd15bd04cea288000802b00cc00a8ea3016720cc00640158002003439e80b3106600d400a809f026239b409940e181c22a82099c73d0f8e038c7cd878f1fba050c0518d2f09ea083a098c12715f62a8457281e71806123a093ce9301c1048694e8a4a81670004006873d00ce20cc01a9375002a027c05981011d262bec848911b046a1f1c27b809d0e0e520cab684c5046e17ec43888211b5e0a42059c001001a019c419803526ea1cf400a809f0fca139c3738aa1152e323c68383ad2ada42441ed8805053a2fcc2bb88ff121e17f418b87f10242297439389a4813f29646138a42802b2ad45228679151a21ac5b08ddb0f6213142848e6a801b003404f801502be0e54035c831035205f200ac00d106200341ca8637013e049c7138bb505aa01ac9ba84790f0216f43378015183e02cc309950f08f61ad40aa409f813e006c04f813d001a0e5409b8192813f003404f8131157e0e546b48ab68263049c04f8131001a0e540968abf26162b0431b8bb500a22fec7b28c1f04e624b47f686b30e2904b600080ed02c5027e096811b024e00341ca81330282389c418815300a21e0c0a68637212206b404f82a30b42273c35586751195027e5678a911336298c19f829d013d054e4d788c115bd05364c98aaf154e097c01e41418002049c099812d090e0f24098800d072a04fe0008c631c4e1de448e81c682670004099800c826300340938395026204bc09bc001026720c401a412d8002049c0068395025a04c4114836d26161de4371848d247e2ae2098c637297504b603c8127025a00341ca812f8e5204bc6b4852515f904be2928ad0825b0004093800d072a01141e6959f166e52ea093c0330019040e081809681ef0004075803480d70ad4546404397362302011c003155636bc408400d801a008c00d400d80462b1c0118abf00460034a3e8d090a1d00360118ac700460034021818500d50206616800080d700049858ca50ef21ec461687710ede020497287491b29010e0118ac7001a008c0c282628047008c095804300d608146b0406b8046010c3f2806b02a2144c095406b8002008c0068e6d015604ac054813d03ee008c09580430ce6003408185bd0371010e011812b01ee010a011c023001e00040118ab51606003435c87e51cda29cc0358127025e2a82093c02300d600343f28ab50d72049a035c001004600347368a73025a2ad4581806b15420cfc2de89bb1156209c374801480d7008c581800d025a040c035412d825a008c007412d825a1352097cae5067e1c6c4dd81e7279221544288415082e101420188d70a8e152c35185d10892285a096c023001a1f9455a86b901ba049e0008ae51376079c42a8851080a100c8fc80c50ca21762084c0010a6a0932011c10900462f9420c812d024e108c801802a825b323c0994127800204240c6800d0772034c34a9119019214b43b78b31255a4fbc74d855d26b204ba084c023001a03dc5e58d61083221a40868109000239b404b85bd1a322f54015410d931e00aa084c0011ac22f2c43483b91d8e1a5429c84b902061b94318885507ca3cd430c93750ae61672081c00107723b1c44040ff81aa1c241e840f781ee135207dc00109621b640f440f9894e000207bc00107720034053c78f18c60344036910f23f214d46db40a18002029c000869518220ee4064852d16624ab42ae889c812f1d24075858f00aa1d3400080eb00aa1d241dc86952662096c255851b0142025c36e40eb80020ee43a4893a81bb00041dc8ec718221a5425c86551aca1b9206dc13714d903560968acf0e6229aa069c001077201b43108d351b2d03460008695019301c488c852d221d02de6cd800081370da40004097901a2422015c003005501e67368000804700340f68001155a19e46748aaf1cda09b2006c00d00360034563800d157a003455f870d0d5a36bc4bd825d15460036006813d015204ac05e86ad004605f419f86a1104d008e00680bd027a1ab409580a9033201e40a881f1104e3fac38686ad2a760d1c21a8c4516b615b40114079801a02f409e870d0d5a04aca9d8049800202a40958dd7027a2d6c1dc8ec7017a1ab40cc81bf042221ac59487b1009216f472588271fd6134405b404980020ee4032808b12024cc2006c00d09a900c633c82ee801b003457d803104322b6a018c00d00622bec0018683134e18dc2dc403180020ee4763800d0006269c5558afb15e619e465287b10f7a)) (q (ReplayFast.packedGroup 6 0x53cc19582e100bd023e04f923100ca25ec006839f011e01bc03887930a5a3acc0de8d21014a043c58e408f8002023c29a83690e3a5302047c08f0001027e0008e6d06e600341cf809f16062bec55a86ad0e1a42446d780a9011a296460181e715ca4c547f5888d195d02a600080031376099408d8045076a2b5c48a8c930539027e0008e6d065a00341cf806d011a027c03780710f2614b4445910e813f000404f85350a6610cc1b584651436188478682e8813f00045fd808f811e22741b5408f800618c40888195020e16e2046c0010116195403f855503921b9203fc0010116195425985eb05c614a444e406d8002000c1328373001a046c02283b50412244c48a891711e625ec03281ed1bae42440e98bf3045a111414e8b5b1a0e2bca032cf350001016e6eb909114a2260c5278fcf07310106594806480331d246f040158b521f2c40c400d801a20bc00a8019029e04ac05490b7016605f40d3833f1a863c6c8b78be907f601fc474890b17960cfc05881ef05560b1c02d8ea08033005409580150fca02a400686e7106602340be4015801a20bc00a809f001a0054020801910662b1c047947f0f062fec3dd8ab929d601b204fc0192615007e0c28dab05bd005600f80151c4d02160008739045257044ea4015802a010400f8019158e2ed44278ac10ce6431200fc0010032007c006883317a22b1c042911901de19648ea40858002003400f8833003200541c4816103f204dc258886d09be1ec43b881430e0e1b64306407ba9820002036c5b500f50066006882f0082005404f801f001e063404280190ef2214c42881ab296606ec201872b216e446406981d11d3a2ccc6a18f1b08320cfc2b581b109960dd45d988e5120a056c21380b08033010404f8085001e007c00680b300da21440d581d100323a4c090406d8082027c03693750166003c04780fd109e18b400a90b7074216ca036c041013e021400f800d003300041e48389031a006403681db1b2d006600081f907920e2405b8071019214b46cb81d9003103f642a81ab03a22ccc20c833f0f623f52042c08501f72e6c0a6402980522c2204fc09f01f6010407e811b0846003a07ec041022d03ee0008015003e003407e88510c6203ec0b486d5108617aa0b4c00101f6005400f800d01fa21443188169125e49120b4c00102ca12c436d81e882cb1b9400040fb802a007c07d800c81fb1de407dc00102c203f409b80fb248a1bec077866303fd04de000883f105a09c42f540fd80021b7c48e89d107ba088c0438659298213b2020c01f002a010400640a3882621bc9b940958006215436285d8812700044e08733026605a403940418e6604cc3e380e31f363f7405280a31f5a1c1a011d07f0001007e04f8023158e0054020801f001a0c143738095020a1f740494095812a2b42042c99f026d008e006882f002a008c020800d003e1b9c04280fc8047003441780010082008a082cbb90911024e2928aaa810b2fec08287dd0109023e00686e7161205ec557408595ca11f491f40418166003441787e5003e003437380850342389c31b866f1b1e55b44dd8ab515421e1c66086a5067e149c465401f802a00341ca8041003e52ec318808f00020e544198ac728fe1ec40ac86e4811f2a8c5638015060a2feca5d939d1582214c7f890b7031e2af455c85a300f5007e1ca8041002a0c1400686e701261de4244885310a2063c0cb819d1066059400f840316122bec572847d1542097c047419d80020e540208023802a0c14006907f1066008a0cbc00100060e540208015060a024c3bc885110a6063c244800d0dce09940448833032e007c5848afb15ca11f412f870a832f000c4288853031e0c145578aa5154e2aac12f849d0e15023e365833f011d007e6eb817b22f61b0456d8a93067e007a0bdc08d1535059600a8bfb156a2abc5528aa719ba2a3455585c914be0afc12f94eb0e420e2a049c3950082003441980930253003c06580d7984e0382049c003001a20cc1ca8041002a0c1404981650f624e8c4ba8d0b0ef6434492588530a8a063c5dd83ad001d024e000800d009705840454041808200341ca88331d4501061ca8015001a060c0ce80410ef22ca404980d702f6005421b8bfb10a6065c55a8afb15ca2b5c5398a591542100cab28c6d00964484094838a832f1f9400686e701c20234316409380022ca43bc83950772248c428863106d6024c0cb880a8083000400a800d030606743e387e5072a1dbc3b881e1106614b4a79804106de031407981b7001a1b9c0d6866d0c5218c4668808d195e2a4a0dbc47d061506b600a8e79001a1b9c4ad886f10d60f6c5488a5d148610747fa8a2a833b000400a800d078e1cfc196854f03122ca43ca819d00ae4ba496f80a5170614d4174419da67200020c4c7c70fe9060e00087c702820594594816981de19648fe84ec82cb00040b0877103c253cc1b780ef0cc6021a0a0c0010f8e02243fa40d7a3fa0002046c33f01ad010600083c906e2037c0748662802b0034417808d001a01044198bd100ce00545478bfb15822b1c5f48169249e375c11c8ab880830034417808d02ca0104046930a8083050404680b300810506000800d016600540468789028252ec318920d07c22b1c752866d032218a4306836b0a5a50ac05f4141800202cc00a83cd0281) (q (ReplayFast.packedGroup 6 0x20e08289ae806b00040038045000a41fc08d818d012200d404a809f014e025c04140a7800600141f189a7265a2bd494e85a110aa097c07386aa8107001404180a180fa1de494e4083857625ec3238082813f2b4456694b31a150256001800507c6267c5328adb1592051c56f8fab0ef655b4326881110a5024600083c90856119c135814a808b0004002907f008a0a0404a80bd024602447b0839481230004002907f0502011404a812303e6001c0a780bd03320c141e4812b012216dc0ba81f528aa03141b88201039a3eec078877f021502460008045024602f4048813d040a34f204ac001000a41fc1408007023602541ca80978c7a00141f18e2702a6342c3c08783134e00f204ac001000e001483f8281012a03ec0484095800241fc00380488123000419a807c8107215442882d5000a0f8c3c2849d0129001e000800520fe0aa400380bd0106048c0a8820b011f001405c8139130205f2041c001000a41fc0a882a902560f8c01a8373106606fc09e8fcf197a21ac43781af0f7e22ca003c001000a0aa483f811b000e1f94006804d1736267a026c8c1008700ac57240078002001400383c9006a10ac6658e15045e0da2003c001000a41fc08d80450502001c0268043017a01b609c817c809b0cb45e6843111265162021c00505021f94021800d800a02e41fa89230826091c43740078002001483f804505021f9408d8833006602dc05d8006800b0034002804d00da20c408c406d801a0134036804d00360004041836d0452023c0008005072a00341cf83d906e1023e0268ab880db01b4a264083809a006c0488ac1157a1dec026801b07d60012029cadd0e1a2b6a026c005011e003402688311d8901360478005001a027c000800d011e025c0368053006a020c00283950c7a16dc1e5811b014201342e889cf0b42389c42a8175005a19d43c18405023d02861ca863d0b6e1f942e8802d1181027e41880c8812f00044e2800c811f01e4002882f00da0034048843b012e029c058895927121ab43bd800d073e023a04bc001012200141ca8045025e064c09e409180660012047c001251a1b32036c8310009004638f8abc800b00447518833000a00449cd404b90663b12018c713257100460188011000a003402583cb0d1e0324026805317f601b2041ca6307522a42029d4a514c9013654d83a914d9012e4198005009a20cc000804b00620014007818d01a61a54038805317f6020c0f691190fba103a041c011000a02441988005031a003c006839f172a2f92036d17b1bae1b0202cc7db0a6627b2025c00d006200140658011013e20cc024c00f1c6619e410c8210806300440068023000a3b140508833266e0ecc142401180f200040188011000a003c00680b300b20224024804a80b3001409480b28093108c1d5810c806320cc008c005001e54240008d35000600040088031000a020c02b800f08b61e744bd8ca50aaa19e410285b9043218c47198837011500c60008d3500060004002800f087625ec0188679042216e410c86311c66022c2598342806319cc015821080230004002800f04ca046c022801100da0db402480e117ca00c420c805880db0014007808f0165012609e81a703f500460008d3500020dcc00280450236003c0368288800b00447518001009200440068ec5006a1a3c06480050796025c04fc68f01ae032204bc00d073e025c399813f0125025e006809703050126002800d0022012405980e50282027c32388510ef20622075c6590bcd039600280490002062499c8b28816702cc09540a5800215642ab86e4809300040028011001a0e7c01a80d10b1e1f1c000873f014a012426c870704fa0da2024c32d0e7e153c02480790002058c1b440a580020cb439f854f00f24ba40a495ab0f4a029400b807303ae2f1407284d90ee21304404851a81cb14644048f8281bb353c00040d18fe20002064c0ab075205f2058c17d0756057a024c00104a23b4a008c833000b00147518005003600140088ac7009202a610c8ab8809300040068f3505710046002801b000a020400840058002001409e800d0162057c1d980ab1cda02f435683ab025606643f28fcf009202a40a840498002001409e812b001a02c40af83ab02fa0ecc0558e6d1f9e0122058c005025602c4059c1a7025606fc43740b186e6001405880b2816f0dcc059c11b051204aa058c0010fca00d40758001027a02f4356803506e604ac0cc802302a23f3c054c1bf068a2f92053ca5107562a62050ca730766296204fca930756292a002c00509a9023e000800300623f3c006811b006a08244bd805921222d6c6eb84450b96244c11683b50bca0cfc20c904680b3003433c827b154a21bc1bb8ddc800b00340028059011e040c04b89f515ad025e211802b0766261a047d23112f619bc31b8e2700561a8c5818afb0a8e017e356827280b300040028e6d00b22c0c4dd8afb0d5a112a02cc001000a39b419680e500561c244bd4005801a027c0028a730766296402c8ab5160629cc848800d0766296457d80650d5a25846018ae5262a055c4134005800200341cf80a70009016e000878f01a245941b581091b6d016606e80970b8a01640504005813e0034918897b011e017c0f6805b076629ac0028a6880bf0004006809f011e0e7c763804180820004763933100e6) (ReplayFast.packedGroup 6 0x368c75e886f1d06326a001c039106600140368265001a171c373800f0106001c08c8abd151e000c560406d811201f2034c8330ef201dc03e802f02e2011432a86590c2e01ca022c5e317d60fd200ec007158e291c4a98a8e801b003403480a3016200e40348005001a01b40c2811310a2079c00e8044816301a400680a3007201c627b883300e101a600280390f8e4fdc006800700d220cc1f080d9000e0f840028d17045e026a034c00d008600e43f280558dce031c27b4043800a0184060400d800e01a402a803901620014021858f017200341fa87a5085901a60588005050200b403440b1800a00e43e380b10ef208ea058d3f701ea345c216819501ce08f204fc0d10281013e0028007179a10c40798ccb1c2a065201cc04f072a00e44bd80b1013e214442986410c862af400283e314c22afc4b0810c813f02c455e80b1013e52da058c039000e027c002804f072a012423c80a7824e389a04fc033009f013c0028039012a4e6a027c0a7013e001c00283e3005a292c5728adb11f22b74a9d8ecb12a6013a04fc09f000a02e400380a7007209144c083f50cda104c43780e114e62c0c52c823f060d027e04f8ac6808700b44cf8042814f001401c80b1014e030206cc793023d030605c83f907ea53cc082838d013502c601c8005012b012426a403b938610bc01d4049829653cc0a6403980920e54016803900922ae40028281005a0e52024c0492736012400280a700da0254024801d158d028e0168ab8812b01145634049800a00e4140802d00d20122016c63d005a2142034c005000e02e4122898107ea19b4051402d8b6e18f400283e310aa174416a802d0a9600f201cc09500d200e41328abd198a0e5442886430c821b346d7811703d63c8a04ac069273601a4053806080d300e402f83eb09a9017e00280bb02ae001c2158981004a01a413c8def08c900e601c877b00be2af41ca85bd000a001c05d818301162f34218806510620fcc00084010526228a02fc77b15e61f94223403980720e5401989af15fa2bd43c2805e80cb04a40ca4039800e00141f18065012a00e493a409580ca0254053c007158e291c4a98007000a0f8c5638a47157a2afc8738ecb009d0256002810b0ef2001c05d81830116065400084ad0a562d6424584d51baa2292048cdef01d901963bc800500c22b0405d8183011604a40ca86550002103c8f385e3095a3ab2030c005000e042c0a280b9011601cc1fa80e70cb222f2003c007012100c601880da800f01840d68007072a2b1c060806180ca389c00380a700ca01844178ac71ac2391c3f48ac080cb03940028065012a195432c810701ae01ca04ac0e50bce17ac25880f702d204d446f4065800e01940588005012e0e540728061012a05c403b88510c6206742f594f320522d544d08190812b043c12c851480ef1de408e406590660186053811b00ca01dc31b85bd1c4e054c5fd88550f021e0c04a811b0ba6062c030829f128623643fc80d88183086404a4077872a0302032c065016206bc03b80a7025a121c07286371c4e1de448e8169079d01de0538065035e10ec041800507c618dc7138c1f00ee215433785bd030223a416a86130a820f520d7c39509a906b631b800507c6389c04a88550b6e0b542e985d10bae06ae0c5854b0219030605380072735029e01980a68007000c060400185c600020d3c2a1000106964938000833b32dc0004197906e00020cac2cf0001064e00185b8831f2ef400041898006221a0c1c747000105ee164800082eb47e40004169a48a00020b1c00307d10586901800082b7096c000415797be00020a6d331000105261ee8000828f1f3c000413f93aa0002043c087000104e64da8000826f34d4000408981120002097c3890001022e045800082535094000412199e6000208fc7a90001045e00187ac821f561c000410d80062042085d4f100010426a3c8000820f0dbc00041058c1a0002081cc63000103f68ff800081f7000c3ec40f7a22a0002078cec7000103be6af800081db309400040e987720002073c0ef00010396076800081bf0dac00040d98006036206bc22b0001034e1118000819708a400040c98436000205dc3c7000102de1dd800081670f2400040b19406000200fc78f003d029e00380a7003502be532872715b5029e0038ac7014e046c21140a7800e027e00e8070812f00040768601241a17a432c8655095201cc1b7821f02e6561a04ac00715710246003801a80e30014022806d81722f4a022c00501720fe46cc83f508262fac229886d0596070c3d88044809b000410d84bc803b001405c85970039011629a876b01ba0e4a01ad32d0e1a069200ec00501720fd4209843f10de005c33680ae800f000400283c9000e480c164959f06d601bc06f801d072a0aa45e6843102ee0fcc0ec826b08c900760228001006a04ac00383c924060dac16480df095e1e8c07b8d4903aa007201ac035008b00041e48005000e0dac16480df2406567c038818d1b2e52a40ec843c806b00041e4836b018a41fc08d87e5003a013489b899e803b000400380f70792480c1b582c901be12bc3d18d4900020b241e4836b2406037c2578529124a122a003c001000a001c022801d006a41fc0a880bd031a0244036401d80020f241ca8bcd08620fcca79826b06e2119407481d90039)))) (q (q (ReplayFast.packedGroup 6 0x5fa006c019001a20cc02f400d803220bc0038003033e02f400e808f02a1001e00c882f003220cc00780110006001c00680250e123c1c61f88f4801f00644178011001a003c00a80030e1204cc00f400f800a003400c800f00d90056007800d00220064002806d0029009600680110032000c384800700ce1bb401680df001e017c1f0400f90660062006c01100060aec019801100060bcc00680a90022000c00680af05e6176c013800e801b004400182bb05e6176c013800c802300444178018802300640038005002201e409b80cb025e1de408380c510a218c401280f3005e0112014c0ef095600140658019020e063c0018709043a051a012c0cb0032041c003806700ae069a008c0250006004431580290152027457d4029800a0f8c00791370c7a2e6c8a5806310a1004600c802500060c144198007006200d40088028806b001400c80a50116019425980870a561ff2018c005003202940128003060a20cc00380690f1205cc04380c31d5202b2012c081006600c401280a3003100c601280710031009601287e5003213dc013c0190dce0682012c025000a0a04007c00f0031009601287e500aa0062012c043003b027c00cc003003204f43898035029d006600c8003003a00cc018401d80320e5400e8003019600d4013802504a5009e00e8079004d00d60198018804b16dc31e8b73020d006600c80030062007409b84d48033009400e8003006a035400ac0030e12001c00281490f1e272c00c91670dbe0cbc03980d3002a059c0ad801707ea10fc1f0403581020072016c0e701f1009e00e80030e12001c09f80e7034a04dc07f8030804b00b400ec003004a0074029800507c600d4659885510a2152c0b14025800602f4386813c803b000c21d803309aa000c21d923104120074002810b0e1202dc02681850212037c0738087165201cc2548b590a5616ac2b1881f0bba0a3c2c5401d800648c400e843a8007009441780270036009c01b813d033200140128003179a01e402780ab02fa05bc0ae84ce806f009c025801a805f44dc55c4027804e00941ca80071062078a013c0030096009c0128395005e00dc0288005009e001c1f18e270c6e4dd43c1885501f600f40c3818b14962a4c71281248097000c0028079004a10c41f9802f04d610c45e6804b01ea1f7c43b81b51a35012e88c8c97024100be0198025804a001c0af802f02a2012c0be81bf224100be012801b004a012c0be8003005e04ac002807900ce001c0af8953020201f4101855522320314075405f80da0012025c833005f0094017801a807f20cc0364027800e01e40278ec4804b009c1cf8003000e00940c7804a804b009c0018007004a0ae409b8118804b009c001800700f200947624037806e2b7a013c03f00be01dc0038a5926ea20cc013403f80be01dc01f8ac680ef000c02f80770146020c05440459b320112041c007106602141f080610106039c0d24083a23204fc03986f7016901de02f803f000e4dd4015403f800a000c03e87790f324464428806b02d618c401f406d80f2038c399878f0f8e050c7ee807d0ede1c1c4648b250345017e02f84d480c73ba416a81aa80bf000c031805f158d01ae1fa83f302d6540a02fc00300c6017c9ff406380f2009202fc05f005e2b1a02fc21900bd018606b809a80bf00bc55c80030f1e00bc0038d6526ea000c0408007158e2afc5308a47156e13347b2874e809f0014003891f02e900e605c898109a900de0039375000a0f8c31e85b7229623044288ee91cce152c07d40278056009a017c003005b01e426a8025800a0264003814d01d210ac4c082ff004a0e72001c003005a00bc027801a805f000c00d8003005a0544017813b017900be0178003017a04f4356812b005a05440cc800507c6053c108820503f61bbc0d9857517f23b2c3b288b2805f1f94001812b005a054405e8513011d00b6001801b005a20bc001812b005a00dc003802f02bd00b60168003006e001c035815e805b000c01b802d02561a0c1084037800600b401b8395025600140c6806d00fa020c6fe8c96806f04f41ca8005000e06340fd841307e60fd46f7846b08d202ec135402d800e000c0af803302560034016802f9066254c0be402d8006006c001801d000a01240be8007001a00cc095895302bd0076019805f09a900360198005008601840318095048a196430f81788007000c417803880070034001801d005a2b6c2928ade803b007400380390006003405080a707c200dc4288631000e02c400280070c52178c0c880f3005e14b407e80cc806f00740508007014e0f8401c80050ef201dc017817116aa0e6c5e982b7006e037c165819b06c9029e41980388143001400e80390006003403e877910a218c40078ae5031a020a00ec0a1007220cc00e8005007202940018007014220cc05388510c6200dc058c66d12e1029e0028039014a000c03b817107360fd401b82cb038614b429a80dd02210296064840c814300e40018005050200b4007c0a10009000605d81830116019432a81970002177c294856306660292001c00f0005028e419801c801f003401c86e7000e04c441980a68007001401c800d106601a400188510c62028c0c68083001d028e002800707c20414a798bf505ce1ddc296811e81070014003809900fa178c103866d0736) (ReplayFast.packedGroup 4 0x307a00ec0030b7a04b4263805c803701e4005c00f000a000c22b877b0022002c1ca4019801e1494002401590620046001800f008e11b2007c00d000615f2006c0030506000c00685230022161c00780cf09b9003e0018005001a148c32380b3195e031406f400d80060a0c001800d001e019c399802d138220bc00481750b0e04cc049807b00e9003e01980030506000c0078587003213740d48005002a003408a823a80030224000400f800600540078282802b000c00a85bb0026002400c84dd002243242c340158006005414140198006008c1414015813e0032008c833001b00cc001846d001a004400c80030012005400180050a4618f43a48fdd091a3ba200cc003001a1e3c6b28011001211b400ac0030495004600182830072000c141800d09aa03a4081805a801b000c141800d00060014003802b001100360018009001a02e4981400f804610ac4c0809100910036001800d0b0e004c6138008801b00340018007000a148c3238009098e064a006c00301d211b4078800d00460102006c0e901161954006808d0006115c2b0870f0d5a04e40b28201091a1b3a006c0e900fd001e00185a4800b05b4001c0030032001c002814f03961cb439580ab0052048a002c00700360064002803f001a001c00c882f02561f94001819f003a)) (q (ReplayFast.packedGroup 3 0x3c00285231f4e115a000c00b0006004c3c480970506002c00680130002026403e803b031a081c4de801703ba3a0c02c853308d607143bb83f10041004e00180090016000c0098833184e161a000c003000201e414140018006000400ac01908ad0046419800a8003000c141800b000600140088001253a148a008c00f000a002c00187790ef604bc22b400b80060a0c0018011072a11b400a801b00161bd400183950b0e007400f81a909b9007e00683950166007c5e68431013205ec0b0806101be02fc198806f08ca07640bb401f8006001400982e51c4e000c003800f000a09a4291863d0f061e048eb86b502aa) (q (ReplayFast.packedGroup 2 0xc0048283000e001400180110b0e000434185bd001a148c31e8188801b000c0008011001a161a000c00b0006003c000807d0f32131c661806a801f002c417801280030004417800a801b008c03a40018006003c00680050002158400484571f4e16842918ca50f6205646d681648003000c00a80010006) (ReplayFast.packedGroup 0 0xb105e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471313 : (runProg 6 (evenMask 217) (s2471313,get4 s2471313 0) p2471313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h48 h58 h59 h61 h64 h94 h107 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2893,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3978,Z845,Z845⟩,Z1488,Z2264⟩,⟨⟨(R u71 Z301 71),(R u123 Z3254 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z982,Z4056,Z982,Z982⟩,(R u1 Z1659 1),(R u43 Z2393 43)⟩,⟨⟨(R u43 Z484 43),Z3501,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,(R u123 Z2638 123)⟩,⟨⟨(R u6 Z641 6),Z3902,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1994 71),Z2767⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3994,Z878,Z878⟩,Z1553,Z2306⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3315 u112 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z4076,Z1000,Z1000⟩,Z1715,(R u48 Z2450 48)⟩,⟨⟨Z532,Z3608,Z532,Z532⟩,Z1194,(R (R Z1876 u5 5) u53 53),Z2659⟩,⟨⟨(R u7 Z688 7),Z3918,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1377,(R u48 Z2028 48),Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3087 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z4016,Z911,Z911⟩,Z1573,Z2337⟩,⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),(R Z4098 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2547⟩,⟨⟨Z569,Z3665,Z569,Z569⟩,(R u57 Z1231 57),(R u6 Z1915 6),Z2681⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,(R u57 (R u43 Z2080 43) 57),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,(R Z4035 u32 32),Z949,Z949⟩,Z1632,Z2374⟩,⟨⟨Z451,Z3427,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4120,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1796 u107 107),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z607,Z3818,Z607,Z607⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1951 70),Z2697⟩,⟨⟨(R Z790 u112 112),Z3956,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1426,Z2161,(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2899,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z852,Z3982,Z852,Z852⟩,Z1500,(R (R Z2271 u107 107) u112 112)⟩,⟨⟨(R u71 Z309 71),(R Z3261 u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z4061,Z986,Z986⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨Z495,Z3521,Z495,Z495⟩,⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,Z2647⟩,⟨⟨(R u6 Z648 6),Z3906,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2002 71),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 (R u121 Z3026 121) 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z4002,Z886,Z886⟩,(R Z1559 u32 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,Z1721,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3613,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1202,Z1883,Z2663⟩,⟨⟨(R u7 Z697 7),Z3926,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1384,Z2043,Z2794⟩⟩,⟨⟨⟨Z141,Z3097,Z141,Z141⟩,⟨Z921,Z4020,Z921,Z921⟩,Z1579,(R u48 Z2342 48)⟩,⟨⟨Z425,Z3382,Z425,Z425⟩,⟨(R u6 Z1067 6),Z4102,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u43 Z1751 43),Z2560⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,Z1269,(R u6 Z1923 6),Z2685⟩,⟨⟨Z735,Z3944,Z735,Z735⟩,Z1413,Z2122,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3231,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z4041,Z957,Z957⟩,(R Z1636 u94 94),(R Z2379 u112 112)⟩,⟨⟨Z459,Z3446,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4134,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,Z2606⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),(R u7 Z1965 7),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z798 1),Z3962,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2167 u105 105) u122 122),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2903,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3986,Z860,Z860⟩,(R Z1505 u32 32),Z2283⟩,⟨⟨(R u71 Z313 71),Z3297,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z4065,Z990,Z990⟩,Z1696,Z2424⟩,⟨⟨Z512,Z3550,Z512,Z512⟩,Z1170,Z1846,Z2651⟩,⟨⟨(R u70 Z661 70),Z3910,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u123 Z1357 123),Z2011,(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 (R u121 Z3038 121) 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z4008,Z895,Z895⟩,Z1564,Z2329⟩,⟨⟨(R u1 Z379 1),Z3325,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1034 117),Z4087,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨Z557,Z3639,Z557,Z557⟩,Z1212,(R u117 Z1890 117),Z2667⟩,⟨⟨(R u7 Z704 7),Z3932,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R Z2062 u112 112),Z2806⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z164,Z164⟩,⟨Z928,Z4026,Z928,Z928⟩,Z1584,Z2348⟩,⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u6 Z1074 6),Z4109,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u43 Z1760 43),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,Z1275,(R u70 Z1938 70),Z2689⟩,⟨⟨(R u48 Z752 48),Z3948,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1417,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2838⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u148 148),Z4046,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1640,(R u48 Z2384 48)⟩,⟨⟨Z468,Z3472,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4139,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1824 u44 44) u164 164),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,(R (R Z1321 u94 94) u122 122),(R u7 Z1973 7),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3968,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,(R u43 Z2183 43),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2908,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,(R Z3990 u32 32),Z872,Z872⟩,Z1547,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3305,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z996,Z4071,Z996,Z996⟩,Z1704,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R Z526 u107 107),Z3598,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1189 u32 32),Z1850,Z2655⟩,⟨⟨(R u70 Z674 70),(R Z3914 u32 32),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u123 Z1367 123),(R u48 Z2019 48),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 Z3083 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z4012,Z902,Z902⟩,Z1569,(R u48 Z2333 48)⟩,⟨⟨(R u1 Z386 1),Z3352,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,(R Z4091 u32 32),Z1041,Z1041⟩,Z1736,Z2541⟩,⟨⟨Z565,Z3645,Z565,Z565⟩,(R u57 Z1223 57),Z1905,Z2677⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R u57 Z2072 57),Z2814⟩⟩,⟨⟨⟨Z190,(R (R (R Z3184 u58 58) u64 64) u190 190),Z190,Z190⟩,⟨Z939,Z4031,Z939,Z939⟩,Z1620,Z2362⟩,⟨⟨Z442,Z3415,Z442,Z442⟩,⟨(R u70 Z1089 70),Z4114,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1775,Z2583⟩,⟨⟨Z599,Z3811,Z599,Z599⟩,Z1286,(R u70 Z1946 70),Z2693⟩,⟨⟨Z771,Z3952,Z771,Z771⟩,Z1421,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u123 Z3243 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,(R Z4050 u32 32),Z978,Z978⟩,(R u1 Z1650 1),(R u48 (R u43 Z2388 43) 48)⟩,⟨⟨Z477,Z3489,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1828,(R u123 Z2628 123)⟩,⟨⟨(R Z631 u69 69),Z3898,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1333,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u65 Z821 65),Z3974,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2896,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3979,Z847,Z847⟩,Z1490,Z2265⟩,⟨⟨(R u71 Z302 71),(R u123 Z3255 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z983,Z4057,Z983,Z983⟩,(R Z1661 u161 161),(R u43 Z2394 43)⟩,⟨⟨(R u43 Z487 43),Z3505,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1150 71),Z4157,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1836,Z2639⟩,⟨⟨(R u6 Z642 6),Z3903,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1997 71),Z2768⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2927 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3997,Z880,Z880⟩,(R Z1555 u32 32),Z2311⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3316 u112 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,(R Z4077 u32 32),Z1001,Z1001⟩,Z1716,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z538,Z3609,Z538,Z538⟩,Z1196,Z1879,Z2660⟩,⟨⟨(R u7 Z691 7),Z3921,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1378,Z2034,Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3088 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z4017,Z913,Z913⟩,Z1575,Z2339⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3376,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,(R Z4099 u32 32),Z1057,Z1057⟩,Z1745,Z2548⟩,⟨⟨Z573,Z3670,Z573,Z573⟩,(R u57 Z1232 57),(R u6 Z1918 6),Z2682⟩,⟨⟨(R u71 Z729 71),Z3941,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,(R u57 Z2081 57),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z4036,Z950,Z950⟩,Z1633,(R Z2376 u112 112)⟩,⟨⟨Z453,Z3441,Z453,Z453⟩,⟨(R Z1105 u94 94),Z4121,(R Z1105 u94 94),(R Z1105 u94 94)⟩,(R Z1797 u107 107),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z609,Z3820,Z609,Z609⟩,(R (R Z1295 u58 58) u154 154),Z1952,Z2698⟩,⟨⟨(R Z791 u112 112),Z3957,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1428,(R (R Z2164 u105 105) u122 122),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2900,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3983,Z854,Z854⟩,(R Z1502 u32 32),(R (R Z2272 u107 107) u112 112)⟩,⟨⟨(R u71 Z310 71),Z3291,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z4062,Z987,Z987⟩,(R (R Z1687 u105 105) u113 113),(R u43 Z2399 43)⟩,⟨⟨Z501,Z3524,Z501,Z501⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2648⟩,⟨⟨(R u6 Z650 6),Z3907,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1354,(R u71 Z2003 71),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 (R u121 Z3027 121) 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z4003,Z889,Z889⟩,Z1561,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3320,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4083,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1722,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3632,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1204,(R u117 Z1884 117),Z2664⟩,⟨⟨(R u7 Z700 7),Z3927,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1385,Z2049,Z2796⟩⟩,⟨⟨⟨Z161,(R Z3104 u122 122),Z161,Z161⟩,⟨Z924,Z4021,Z924,Z924⟩,Z1581,(R u48 Z2343 48)⟩,⟨⟨Z427,Z3384,Z427,Z427⟩,⟨(R u6 Z1069 6),Z4104,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z577,Z3742,Z577,Z577⟩,Z1271,(R u6 Z1924 6),Z2686⟩,⟨⟨Z739,Z3945,Z739,Z739⟩,Z1414,Z2124,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z4042,Z963,Z963⟩,(R Z1637 u94 94),(R Z2381 u112 112)⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4136,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1812,Z2610⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u7 Z1967 7),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z800 1),Z3965,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2168 u105 105) u122 122),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2904,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3987,Z863,Z863⟩,Z1534,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3299,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z4066,Z992,Z992⟩,Z1698,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R Z522 u107 107),Z3581,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1176,Z1847,Z2652⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 Z1358 123),(R u48 Z2013 48),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 (R u121 Z3040 121) 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z4009,Z896,Z896⟩,Z1565,(R u48 Z2330 48)⟩,⟨⟨(R u1 Z382 1),Z3327,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1035,Z4088,Z1035,Z1035⟩,Z1730,(R u57 Z2502 57)⟩,⟨⟨Z562,Z3641,Z562,Z562⟩,Z1213,(R u117 Z1892 117),Z2674⟩,⟨⟨(R u7 Z706 7),Z3933,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R Z2063 u112 112),Z2811⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z187,Z187⟩,⟨Z929,Z4028,Z929,Z929⟩,Z1585,Z2354⟩,⟨⟨Z434,Z3390,Z434,Z434⟩,⟨(R u6 Z1076 6),Z4110,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u43 Z1763 43),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z586,Z3769,Z586,Z586⟩,Z1277,(R u70 Z1940 70),Z2690⟩,⟨⟨(R Z760 u32 32),Z3949,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1418,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2839⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z975 u148 148),Z4047,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1644 1),(R u48 Z2385 48)⟩,⟨⟨Z469,Z3473,Z469,Z469⟩,⟨(R u7 Z1129 7),Z4147,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1825 u44 44) u164 164),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z625,Z3895,Z625,Z625⟩,Z1322,(R u7 Z1974 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3971,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u43 Z2185 43),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2909,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3991,Z873,Z873⟩,Z1549,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3308,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z997,Z4073,Z997,Z997⟩,Z1705,(R u48 Z2437 48)⟩,⟨⟨Z527,Z3602,Z527,Z527⟩,Z1190,Z1851,Z2656⟩,⟨⟨(R u70 Z677 70),Z3915,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u123 Z1368 123),(R u48 Z2022 48),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 Z3084 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z4013,Z903,Z903⟩,Z1570,Z2334⟩,⟨⟨(R Z391 u137 137),Z3353,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u117 Z1043 117),(R Z4093 u32 32),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1741,Z2542⟩,⟨⟨Z566,Z3651,Z566,Z566⟩,(R u57 Z1225 57),(R u6 Z1909 6),Z2678⟩,⟨⟨(R u71 Z721 71),Z3937,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R u57 Z2074 57),Z2815⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3198,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z4032,Z945,Z945⟩,Z1621,Z2363⟩,⟨⟨Z443,Z3417,Z443,Z443⟩,⟨(R u70 Z1093 70),Z4116,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1778,Z2586⟩,⟨⟨(R Z601 u5 5),Z3813,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1947 70),Z2694⟩,⟨⟨Z777,(R Z3953 u32 32),Z777,Z777⟩,Z1423,Z2154,(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u123 Z3244 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z979,Z4051,Z979,Z979⟩,(R u1 Z1653 1),(R u48 (R u43 Z2389 43) 48)⟩,⟨⟨(R u43 Z478 43),Z3491,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1830,(R u123 Z2629 123)⟩,⟨⟨Z633,Z3899,Z633,Z633⟩,Z1334,(R u71 Z1988 71),Z2764⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z2889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2897,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z3980,Z849,Z849⟩,Z1491,Z2269⟩,⟨⟨(R u71 Z303 71),(R u123 Z3256 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z4059,Z984,Z984⟩,(R u65 Z1670 65),(R u43 Z2395 43)⟩,⟨⟨(R u43 Z490 43),Z3517,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1152 71),Z4162,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,(R u123 Z2640 123)⟩,⟨⟨(R u6 Z644 6),Z3904,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1999 71),Z2770⟩⟩,⟨⟨⟨Z35,(R u57 Z2928 57),Z35,Z35⟩,⟨Z882,Z3998,Z882,Z882⟩,(R Z1557 u32 32),Z2317⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3317,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z4078,Z1002,Z1002⟩,Z1718,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3610,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1198,Z1880,Z2661⟩,⟨⟨(R u7 Z694 7),Z3922,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1379,Z2038,Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3095,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4018,Z916,Z916⟩,Z1576,(R u48 Z2340 48)⟩,⟨⟨Z421,Z3378,Z421,Z421⟩,⟨(R u6 Z1063 6),(R Z4100 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2551⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,(R u57 Z1234 57),(R u6 Z1920 6),Z2683⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u57 Z2083 57),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3210 u94 94) u122 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z4037,Z951,Z951⟩,(R Z1634 u94 94),(R Z2377 u112 112)⟩,⟨⟨Z454,Z3443,Z454,Z454⟩,⟨Z1110,Z4122,Z1110,Z1110⟩,(R Z1798 u107 107),(R Z2593 u122 122)⟩,⟨⟨Z610,Z3821,Z610,Z610⟩,Z1309,Z1958,Z2699⟩,⟨⟨Z792,Z3958,Z792,Z792⟩,Z1431,(R Z2165 u105 105),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2901,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3984,Z856,Z856⟩,(R Z1503 u32 32),(R (R Z2274 u107 107) u112 112)⟩,⟨⟨(R u71 Z311 71),Z3292,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z4063,Z988,Z988⟩,Z1693,(R u43 Z2401 43)⟩,⟨⟨Z503,Z3545,Z503,Z503⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,Z1842,Z2649⟩,⟨⟨(R u6 Z651 6),Z3908,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u123 Z1355 123),(R u71 Z2004 71),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 (R u121 Z3029 121) 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z4004,Z892,Z892⟩,Z1562,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3321,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4084,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1724,(R u57 Z2490 57)⟩,⟨⟨Z554,Z3633,Z554,Z554⟩,Z1207,(R u117 Z1886 117),Z2665⟩,⟨⟨(R u7 Z701 7),Z3928,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R Z2059 u112 112),Z2797⟩⟩,⟨⟨⟨Z162,Z3158,Z162,Z162⟩,⟨Z925,Z4023,Z925,Z925⟩,Z1582,(R u48 Z2345 48)⟩,⟨⟨Z428,Z3385,Z428,Z428⟩,⟨(R u6 Z1071 6),Z4106,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u43 Z1754 43),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z578,Z3746,Z578,Z578⟩,Z1272,(R u6 Z1925 6),Z2687⟩,⟨⟨(R u48 Z743 48),Z3946,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1415,Z2126,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z965,Z4044,Z965,Z965⟩,Z1638,Z2382⟩,⟨⟨Z463,Z3470,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4137,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1820 u44 44) u164 164),Z2613⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),(R u117 Z2742 117)⟩,⟨⟨(R u1 Z802 1),Z3966,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1453 u61 61) u157 157),(R Z2169 u122 122),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2906,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3988,Z866,Z866⟩,Z1545,(R Z2298 u173 173)⟩,⟨⟨Z315,Z3301,Z315,Z315⟩,⟨Z993,Z4068,Z993,Z993⟩,Z1699,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R Z524 u107 107),Z3582,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1184 u32 32),Z1848,Z2653⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,(R u48 Z2016 48),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 (R Z3050 u107 107) 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4010,Z898,Z898⟩,Z1566,(R u48 Z2331 48)⟩,⟨⟨(R u1 Z383 1),Z3328,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1037 117),Z4089,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1731,(R u57 Z2503 57)⟩,⟨⟨Z563,Z3642,Z563,Z563⟩,Z1214,(R u117 Z1895 117),Z2675⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1396 u32 32),(R u57 (R u43 Z2067 43) 57),Z2812⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z188,Z188⟩,⟨Z931,Z4029,Z931,Z931⟩,Z1586,Z2360⟩,⟨⟨Z437,Z3412,Z437,Z437⟩,⟨(R u6 Z1077 6),Z4111,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1769,Z2579⟩,⟨⟨Z590,Z3773,Z590,Z590⟩,Z1280,(R u70 Z1941 70),Z2691⟩,⟨⟨Z766,Z3950,Z766,Z766⟩,Z1419,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2840⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z976 u148 148),Z4048,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1647 1),(R u48 Z2386 48)⟩,⟨⟨Z472,Z3475,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4149,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1826,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1327,(R u7 Z1976 7),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3972,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u43 Z2188 43),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2910,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3992,Z875,Z875⟩,Z1550,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3311 u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z4074,Z998,Z998⟩,Z1707,(R u48 Z2439 48)⟩,⟨⟨Z528,Z3603,Z528,Z528⟩,Z1191,Z1852,Z2657⟩,⟨⟨(R Z682 u94 94),Z3916,(R Z682 u94 94),(R Z682 u94 94)⟩,(R Z1369 u89 89),Z2023,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 Z3085 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z4014,Z905,Z905⟩,Z1571,Z2335⟩,⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1045 117),(R Z4095 u32 32),(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1742,Z2544⟩,⟨⟨Z567,Z3661,Z567,Z567⟩,(R u57 Z1226 57),(R u6 Z1912 6),Z2679⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u57 (R u43 Z2076 43) 57),Z2823⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3205 u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z4033,Z947,Z947⟩,Z1622,Z2365⟩,⟨⟨Z448,Z3422,Z448,Z448⟩,⟨(R u70 Z1095 70),Z4117,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3816,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1949 70),Z2695⟩,⟨⟨(R Z787 u112 112),(R Z3954 u32 32),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1424,Z2156,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3245,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z980,Z4052,Z980,Z980⟩,(R u1 Z1655 1),(R u48 Z2390 48)⟩,⟨⟨Z480,Z3495,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1831,Z2630⟩,⟨⟨(R u6 Z635 6),Z3900,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1336,(R u71 Z1991 71),Z2765⟩,⟨⟨(R u65 Z830 65),Z3976,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2898,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z850,Z3981,Z850,Z850⟩,Z1499,(R (R Z2270 u107 107) u112 112)⟩,⟨⟨(R u71 Z308 71),Z3257,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z985,Z4060,Z985,Z985⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨(R u43 Z493 43),Z3519,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2000 71),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z4001,Z884,Z884⟩,(R Z1558 u32 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z368,Z3318,Z368,Z368⟩,⟨Z1003,Z4079,Z1003,Z1003⟩,Z1720,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3611,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1200,(R u117 Z1881 117),Z2662⟩,⟨⟨(R u7 Z695 7),Z3925,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1383,Z2040,Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3096,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,(R Z4019 u32 32),Z919,Z919⟩,Z1578,(R u48 Z2341 48)⟩,⟨⟨Z424,Z3380,Z424,Z424⟩,⟨(R u6 Z1065 6),(R Z4101 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u43 Z1748 43),Z2553⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,(R u57 Z1235 57),(R u6 Z1921 6),Z2684⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1412,Z2117,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3211,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z4039,Z952,Z952⟩,(R Z1635 u94 94),(R Z2378 u112 112)⟩,⟨⟨Z457,Z3445,Z457,Z457⟩,⟨(R u7 Z1116 7),Z4133,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2594⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,(R (R Z1316 u89 89) u94 94),(R u7 Z1962 7),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z795 1),Z3961,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1434,(R (R Z2166 u105 105) u122 122),Z2860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3985,Z858,Z858⟩,(R Z1504 u32 32),Z2276⟩,⟨⟨(R u71 Z312 71),Z3294,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,(R Z4064 u32 32),Z989,Z989⟩,Z1695,Z2422⟩,⟨⟨Z506,Z3546,Z506,Z506⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,Z1845,Z2650⟩,⟨⟨(R u6 Z653 6),Z3909,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1356,Z2005,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 (R u121 Z3036 121) 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z4007,Z894,Z894⟩,Z1563,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3323,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1032,Z4086,Z1032,Z1032⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨Z555,Z3635,Z555,Z555⟩,Z1210,Z1889,Z2666⟩,⟨⟨(R u7 Z703 7),Z3931,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R Z2061 u112 112),Z2805⟩⟩,⟨⟨⟨Z163,Z3178,Z163,Z163⟩,⟨Z926,Z4025,Z926,Z926⟩,Z1583,Z2346⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u6 Z1073 6),Z4107,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u43 Z1757 43),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z579,Z3749,Z579,Z579⟩,Z1274,(R u70 Z1935 70),Z2688⟩,⟨⟨(R u48 Z746 48),Z3947,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1416,Z2135,Z2837⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z972 u148 148),Z4045,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1639 u94 94),(R u48 (R u43 Z2383 43) 48)⟩,⟨⟨Z466,Z3471,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4138,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1823 u44 44) u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R u7 Z1971 7),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3967,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1454 u61 61) u157 157),(R u43 Z2181 43),Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2907,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z3989 u32 32),Z868,Z868⟩,Z1546,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3303,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,Z4070,Z995,Z995⟩,Z1701,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R Z525 u107 107),Z3586,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1187 u32 32),Z1849,Z2654⟩,⟨⟨(R u70 Z670 70),(R Z3913 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u123 Z1366 123),Z2017,(R u117 Z2784 117)⟩⟩,⟨⟨⟨Z88,Z3052,Z88,Z88⟩,⟨Z900,Z4011,Z900,Z900⟩,Z1567,(R u48 Z2332 48)⟩,⟨⟨(R u1 Z385 1),Z3351,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1039 117),(R Z4090 u32 32),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1733,(R Z2511 u53 53)⟩,⟨⟨Z564,Z3644,Z564,Z564⟩,(R u57 Z1220 57),(R Z1900 u69 69),Z2676⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1400 u32 32),(R u57 Z2070 57),Z2813⟩⟩,⟨⟨⟨Z189,(R (R (R Z3183 u58 58) u61 61) u190 190),Z189,Z189⟩,⟨Z933,Z4030,Z933,Z933⟩,Z1618,Z2361⟩,⟨⟨Z440,Z3413,Z440,Z440⟩,⟨(R u70 Z1086 70),Z4112,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1773,Z2580⟩,⟨⟨Z596,Z3810,Z596,Z596⟩,Z1281,(R u70 Z1944 70),Z2692⟩,⟨⟨Z768,Z3951,Z768,Z768⟩,Z1420,(R (R Z2142 u58 58) u170 170),Z2841⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u123 Z3242 123),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z977 u148 148),Z4049,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1649 1),(R u48 (R u43 Z2387 43) 48)⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨(R Z1132 u151 151),Z4150,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1827,(R u123 Z2625 123)⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1328,(R u7 Z1977 7),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z814 u145 145),Z3973,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1478 u94 94) u125 125),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3993,Z876,Z876⟩,Z1552,Z2304⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3313 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z4075,Z999,Z999⟩,Z1710,(R u48 Z2444 48)⟩,⟨⟨Z529,Z3606,Z529,Z529⟩,Z1193,(R (R Z1875 u5 5) u53 53),Z2658⟩,⟨⟨Z686,Z3917,Z686,Z686⟩,Z1375,(R u48 Z2025 48),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3086 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4015,Z907,Z907⟩,Z1572,Z2336⟩,⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1048 117),(R Z4096 u32 32),(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1743,Z2545⟩,⟨⟨Z568,Z3663,Z568,Z568⟩,(R u57 Z1229 57),(R u6 Z1914 6),Z2680⟩,⟨⟨(R u71 Z726 71),Z3939,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,(R u57 (R u43 Z2078 43) 57),Z2824⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z948,Z4034,Z948,Z948⟩,Z1623,Z2372⟩,⟨⟨Z450,Z3425,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4119,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1794 u107 107),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z604 u5 5),Z3817,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1950 70),Z2696⟩,⟨⟨(R Z789 u112 112),Z3955,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1425,Z2158,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3247,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z4054,Z981,Z981⟩,(R u1 Z1656 1),(R u48 Z2392 48)⟩,⟨⟨(R u43 Z481 43),Z3500,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,(R u123 Z2637 123)⟩,⟨⟨(R u6 Z638 6),Z3901,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,(R u71 Z1993 71),Z2766⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3977,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1487,Z2263,Z2892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471313 ok2471313)
