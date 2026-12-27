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
private def s2469306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773386943) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 126456051843126) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 68725718556701)) (node (node (lf 1433745) (lf 3244331) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 3691175955) (lf 12482723845) (lf 3691175955) (lf 3691175955)) (lf 3557187619) (lf 6241755205) (lf 9150634525732254580904)) (node (node (lf 14832345243) (lf 1573009) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 46734814781461) (lf 9372026984762097385646))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 14228652116) (lf 56628003282983) (lf 56628003282983)) (lf 17248559281) (lf 6376087631)) (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (lf 1417387) (lf 468418346611163204) (lf 16040911015)) (node (node (lf 252215324504653832) (lf 16643981317) (lf 252215324504653832) (lf 252215324504653832)) (lf 12416622757) (lf 5436465223) (lf 68727060930605)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 12550758555) (lf 6376022039) (lf 141303419314353))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 119860995244116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 111063963566275) (lf 140202699612319)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 128106595131529) (lf 62129454227529)) (node (node (lf 7969822186296669536392) (lf 12482723847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091735) (lf 16040714439) (lf 132507057823949)) (node (node (lf 2214830105) (lf 139648178307096) (lf 2214830105) (lf 2214830105)) (lf 16980123805) (lf 51133398278171) (lf 1892535))) (node (node (node (lf 1286289) (lf 3244315) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 138553766936676) (lf 101716168335497) (lf 101716168335497)) (lf 117111747289283) (lf 6778806307)) (node (node (lf 117108525670547) (lf 57349) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126800) (lf 120410282221763) (lf 136904835915977)) (node (node (lf 102815008776339) (lf 16643981319) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 941365585509941392) (lf 13503584177088541343790)) (node (node (lf 3615787041520735256611) (lf 12886376500) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823216672799) (lf 1810525) (lf 17249050845)))) (node (node (node (node (lf 548883) (lf 141304359002305) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 139650191573046) (lf 125905692565667) (lf 125905692565667)) (lf 7084410014100092207262) (lf 121510733455517)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (lf 11745452195) (lf 98531217785703672605851654) (lf 127558718357668)) (node (node (lf 100615582834835) (lf 13422362629) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 13758980293) (lf 15906463915)) (node (node (lf 1286293) (lf 14228267092) (lf 1286293) (lf 1286293)) (lf 136902151184537) (lf 46734747664404) (lf 62129856716849))) (node (node (node (lf 303109) (lf 3260675) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 16107700336) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 1040479)) (node (node (lf 1812111379) (lf 3227975) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 114912455614661) (lf 1908841)) (node (node (lf 119307280507029) (lf 17046683653) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 7449731147) (lf 13429788193594314162220)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 12953542829) (lf 6308904982) (lf 9445818464107209818288))) (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 136353669906516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412128323) (lf 139652943691934)) (node (node (lf 46731190509587) (lf 3195245) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 32437539397651) (lf 13422362631) (lf 32437539397651) (lf 32437539397651)) (lf 12819292327) (lf 5436465229) (lf 139104127590605)) (node (node (lf 106113677893785) (lf 12886278184) (lf 106113677893785) (lf 106113677893785)) (lf 1135012671697354924) (lf 423388948615217178) (lf 17249018073))) (node (node (node (lf 1679493) (lf 3244321) (lf 1679493) (lf 1679493)) (node (lf 128104447385737) (lf 138553901154406) (lf 128104447385737) (lf 128104447385737)) (lf 125907840344261) (lf 1876069)) (node (node (lf 117110136316053) (lf 139269) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849709) (lf 13893198019) (lf 132506789388489)) (node (node (lf 837756402579759250) (lf 17046683655) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511308765289750265880) (lf 696403) (lf 16175194319)) (node (node (lf 93469629776035) (lf 125356405981236) (lf 93469629776035) (lf 93469629776035)) (lf 11732696719070564040734) (lf 6241869853) (lf 8523726942)))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 119859250413626) (lf 125906229469349) (lf 125906229469349)) (lf 12953575601) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3162431) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 927851487757353094) (lf 61029808365639)) (node (node (lf 819742003801809030) (lf 14630469637) (lf 819742003801809030) (lf 819742003801809030)) (lf 31339638579237) (lf 14832771277) (lf 130857723052202)) (node (node (lf 2214846491) (lf 15302008932) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433495704) (lf 119311307415701) (lf 508966138500743216))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 116561655005256) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 6376087631)) (node (node (lf 5570224147) (lf 3244363) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 128107132035271) (lf 57731273498665)) (node (node (lf 119307280507017) (lf 1187975) (lf 119307280507017) (lf 119307280507017)) (lf 34638307680279) (lf 14027448523) (lf 16175177933)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 12550840477) (lf 119311307448473) (lf 811059))) (node (node (node (lf 110512261243017) (lf 3195157) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325284) (lf 126458467762266) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 55531042054213) (lf 6241787937)) (node (node (lf 46732801155093) (lf 3162479) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 10404224882845128286226) (lf 14630469639) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 1335331) (lf 125355600674856) (lf 1335331) (lf 1335331)) (lf 1135012671294636188) (lf 122610379350171) (lf 141303956185305))) (node (node (node (lf 918828892453732484) (lf 3178789) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412634141899923931268) (lf 55531981545509)) (node (node (lf 7822230220957683957892) (lf 10200743941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751766697) (lf 1679437) (lf 128108474212521)) (node (node (lf 1946378261) (lf 11275477032) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 745555) (lf 132507192058031)) (node (node (lf 55528357404707) (lf 138550545711156) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117051) (lf 68725718605901) (lf 69826371108926)))) (node (node (node (node (lf 1597575) (lf 1157564759124410560) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 136351925076026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744825) (lf 1135028616763637916)) (node (node (lf 401425) (lf 3309887) (lf 401425) (lf 401425)) (lf 7315267629) (lf 1646665) (lf 468430992672604198)) (node (node (lf 13745439023113) (lf 15435874309) (lf 13745439023113) (lf 13745439023113)) (lf 30789882757140) (lf 15906611405) (lf 68727060930661)) (node (node (lf 2080595991) (lf 16107315312) (lf 2080595991) (lf 2080595991)) (lf 34088820293658) (lf 118761551593620) (lf 141303419347177))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 131954818023496) (lf 127005338443943) (lf 127005338443943)) (lf 3615931174303144902723) (lf 69825364451359)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 119311039013061) (lf 66527500755017)) (node (node (lf 119309428007061) (lf 12080021511) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913945622) (lf 13893198023) (lf 15906676909)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953493677) (lf 119311240331416) (lf 2040039))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 139652607492186) (lf 97318121824421) (lf 97318121824421)) (lf 97926681115943859833552900) (lf 6308888608)) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 1486237360290627659) (lf 128108608659625)) (node (node (lf 120407194837147) (lf 15435874311) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 114912858317001) (lf 69826572574767)) (node (node (lf 6644080675) (lf 138549740404776) (lf 6644080675) (lf 6644080675)) (lf 69823216705591) (lf 122060556427418) (lf 1024108))) (node (node (node (lf 647199) (lf 3227943) (lf 647199) (lf 647199)) (lf 1342097980676988962) (lf 1630279) (lf 468429893160960036)) (node (node (lf 1677910035) (lf 12080021509) (lf 1677910035) (lf 1677910035)) (lf 7084346957107568115856) (lf 7315497035) (lf 136904835670185)) (node (node (lf 6241361941) (lf 12215001142) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 6107586579) (lf 16040911055)) (node (node (lf 55528894308389) (lf 109963377180726) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 6241820701) (lf 141304358756543))))) (node (node (node (node (node (lf 155655) (lf 1153061708313116862) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 131953610063926) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 105181121517887267174711324)) (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (lf 11611234467) (lf 6912811079) (lf 130307497435301)) (node (node (lf 3691241495) (lf 12483338298) (lf 3691241495) (lf 3691241495)) (lf 3557187603) (lf 7315497029) (lf 9150666052579047833768)) (node (node (lf 10805813397) (lf 13422362641) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 51132995510293) (lf 1974385))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 14631305306) (lf 56628540153895) (lf 56628540153895)) (lf 17248559265) (lf 8523604059)) (node (node (lf 1712273) (lf 3342661) (lf 1712273) (lf 1712273)) (lf 15906218155) (lf 468414498119122952) (lf 131407143297191)) (node (node (lf 252219172996694024) (lf 16644087928) (lf 252219172996694024) (lf 252219172996694024)) (lf 12416622741) (lf 6376005711) (lf 68726792429645)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 5570617367) (lf 9445818464107210014928))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 125358553464916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 139652943790286)) (node (node (lf 29138736029715) (lf 3228003) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 128107668971721) (lf 62129454227497)) (node (node (lf 7969822190145161576584) (lf 12483354682) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308727) (lf 16040845519) (lf 132507057823917)) (node (node (lf 10625473221738958618640) (lf 98967321215016) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980025517) (lf 423388948615282762) (lf 139654621610166))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 139653278580836) (lf 128105521160359) (lf 128105521160359)) (lf 125907840311491) (lf 6913024067)) (node (node (lf 117110136283283) (lf 1105925) (lf 117110136283283) (lf 117110136283283)) (lf 11216124826914660876304) (lf 13758980291) (lf 136904835915945)) (node (node (lf 120407194820755) (lf 16644104312) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 1080978823360118928) (lf 13503584176538181550126)) (node (node (lf 11208532131) (lf 109963242962996) (lf 11208532131) (lf 11208532131)) (lf 11732412989545260630046) (lf 6241869909) (lf 140754468831452)))) (node (node (node (node (lf 548899) (lf 141304358969537) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 12886425658) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751483038) (lf 139103053766861)) (node (node (lf 1433759) (lf 3178809) (lf 1433759) (lf 1433759)) (lf 12550791339) (lf 113812943986883) (lf 129757741613220)) (node (node (lf 100615985504407) (lf 13422862408) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 14832738507) (lf 16040681643)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 50583239688212) (lf 508967238281003088))) (node (node (node (lf 565253) (lf 3293443) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 16644571256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 778271)) (node (node (lf 5570207763) (lf 3342663) (lf 5570207763) (lf 5570207763)) (lf 1417381) (lf 119310502125765) (lf 62129454243941)) (node (node (lf 88520954929289) (lf 17046741118) (lf 88520954929289) (lf 88520954929289)) (lf 31339772796951) (lf 6375989319) (lf 13429788191944442740780)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 12953542813) (lf 5503500310) (lf 9445818464106941382832))) (node (node (node (lf 79790579942186610048679940) (lf 3293455) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 6376104017)) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 7969930299079227113608) (lf 66528037642313)) (node (node (lf 50031738724379) (lf 13422878792) (lf 50031738724379) (lf 50031738724379)) (lf 12819292311) (lf 5436465225) (lf 139104127590573)) (node (node (lf 725166411895472272) (lf 109962437656616) (lf 725166411895472272) (lf 725166411895472272)) (lf 1135012671697354908) (lf 414381199000682522) (lf 16712016089))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377215173) (lf 57731139264549)) (node (node (lf 117110136348821) (lf 1187845) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 14698537163) (lf 132506789388457)) (node (node (lf 981886983818403986) (lf 17046757502) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719541) (lf 6107603027) (lf 16175194287)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 51133398294605) (lf 8523726910)))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 125356808634426) (lf 125906229502117) (lf 125906229502117)) (lf 12953575585) (lf 1135028616763703500)) (node (node (lf 1187857) (lf 3211583) (lf 1187857) (lf 1187857)) (lf 3020251173) (lf 1035937878814244998) (lf 61029808136231)) (node (node (lf 819742003734659206) (lf 14630821978) (lf 819742003734659206) (lf 819742003734659206)) (lf 31339638579221) (lf 15906513101) (lf 15839346858)) (node (node (lf 2214846487) (lf 15435874321) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 121510330671253) (lf 141303419363565))) (node (node (node (lf 1613957) (lf 3211529) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 119860189937736) (lf 100616656707747) (lf 100616656707747)) (lf 5570617411) (lf 8523604059)) (node (node (lf 3422773267) (lf 3342667) (lf 3422773267) (lf 3422773267)) (lf 3288719399) (lf 114912455614601) (lf 66528037642343)) (node (node (lf 119309428007063) (lf 10201653272) (lf 119309428007063) (lf 119309428007063)) (lf 30239992635415) (lf 14027448519) (lf 16175177901)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 16980074677) (lf 136903762026649) (lf 679987))) (node (node (node (lf 6198790635083801870468) (lf 3227925) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174991453258285064) (lf 131956025983066) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 55531042086981) (lf 6308986960)) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 10404368998033204142098) (lf 14630838362) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 7583965261) (lf 62129856897103)) (node (node (lf 2617548835) (lf 126455112319016) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 121510733373595) (lf 1153058409375531192))) (node (node (node (lf 253959) (lf 3227941) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670170696942895236) (lf 59930162274341)) (node (node (lf 7822230220957885309060) (lf 10201636888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030833321) (lf 5436448843) (lf 136905372803273)) (node (node (lf 6241361947) (lf 12080021521) (lf 6241361947) (lf 6241361947)) (lf 106115288719513) (lf 680003) (lf 140203907735759)) (node (node (lf 55528894275619) (lf 139650057355316) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372719) (lf 68725718605853) (lf 17249067247)))) (node (node (node (node (lf 1335443) (lf 1157564758855909568) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 106115691323553) (lf 1135028616360984732)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (lf 7315234853) (lf 44535120453701) (lf 495453140528185382)) (node (node (lf 18143619768329) (lf 15436128358) (lf 18143619768329) (lf 18143619768329)) (lf 252230719546621972) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 4228112411) (lf 16643981329) (lf 4228112411) (lf 4228112411)) (lf 32438948806682) (lf 120960574849172) (lf 132507057856689))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 136352864600136) (lf 127005875314855) (lf 127005875314855)) (lf 13356277955) (lf 8523604047)) (node (node (lf 10403094675) (lf 3178845) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 6789122479188201341064) (lf 12080701492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252231819058266134) (lf 14966972619) (lf 16980484301)) (node (node (lf 1318945) (lf 131951596797976) (lf 1318945) (lf 1318945)) (lf 12953493661) (lf 136354006204568) (lf 2039991))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 126459138850916) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342723) (lf 6174670880)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 113813212455107) (lf 136905372803303)) (node (node (lf 102814874558611) (lf 15436144742) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 132505178595533) (lf 69826438291535)) (node (node (lf 2886000675) (lf 139649252048936) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 999920078253801626) (lf 1024092))) (node (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (lf 1342104577880981547) (lf 4899528771) (lf 486445941139210276)) (node (node (lf 30238650343447) (lf 12080685108) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 10805813403) (lf 12482723857) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 1744981) (lf 16040911023)) (node (node (lf 55528894341157) (lf 116560447045686) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 8389369933) (lf 17114718431))))) (node (node (node (node (node (lf 286727) (lf 141304359002361) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 136351656640566) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 121510733455565)) (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (lf 12550774955) (lf 6912794691) (lf 129757943210180)) (node (node (lf 84022336846697872777953286) (lf 1572869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 7315628109) (lf 9150666052578913616040)) (node (node (lf 1319069) (lf 13422960712) (lf 1319069) (lf 1319069)) (lf 106115288604825) (lf 50583239802948) (lf 62129856946281))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 56628003266595) (lf 15302393956) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 468418346611163144) (lf 15503777959)) (node (node (lf 252219172996677640) (lf 16912449541) (lf 252219172996677640) (lf 252219172996677640)) (lf 12148056213) (lf 7449747535) (lf 68726792429613)) (node (node (lf 10805829787) (lf 17046839422) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 6375923735) (lf 9445818464107210014896))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 8486322021408760414342) (lf 126458065109076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 46734143692867) (lf 122610177917086)) (node (node (lf 46730922074131) (lf 3309923) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 119311039013001) (lf 66527500738633)) (node (node (lf 7969822190145161560200) (lf 1572871) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639143) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 88521357631641) (lf 100066832859176) (lf 88521357631641) (lf 88521357631641)) (lf 16980025501) (lf 3468402267056396386330) (lf 2039929))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 131956831289446) (lf 128104984289445) (lf 128104984289445)) (lf 125908377182403) (lf 6913024035)) (node (node (lf 99516339658901) (lf 1089543) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 14698520779) (lf 128108608430249)) (node (node (lf 120409073901723) (lf 16912449543) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 1080978823360086160) (lf 16175194343)) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (lf 11732696719070832541726) (lf 6241869901) (lf 2089087)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358904001) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 109963645616186) (lf 99517413531813) (lf 99517413531813)) (lf 9371806279240076607646) (lf 139103053766813)) (node (node (lf 1695903) (lf 3211577) (lf 1695903) (lf 1695903)) (lf 12550758563) (lf 127007083520195) (lf 1062977070777794724)) (node (node (lf 100615985488019) (lf 14227767301) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 15906480331) (lf 15973843146)) (node (node (lf 1810589) (lf 14630920282) (lf 1810589) (lf 1810589)) (lf 9150449853405433594008) (lf 121510599237829) (lf 508967238281003056))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 16913006716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570601027) (lf 8523604047)) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 128106595147973) (lf 66527500755045)) (node (node (lf 119307817394327) (lf 1187847) (lf 119307817394327) (lf 119307817394327)) (lf 34638441930775) (lf 7449731143) (lf 16175177957)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 16980123835) (lf 6308806678) (lf 9445818463007429755056))) (node (node (node (lf 79791760533807327459983364) (lf 3326223) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 139652204838996) (lf 26940786647049) (lf 26940786647049)) (lf 46734412161093) (lf 6376103969)) (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 12282290327) (lf 7583965263) (lf 9298240007367613317292)) (node (node (lf 864779649745649808) (lf 116559507521576) (lf 864779649745649808) (lf 864779649745649808)) (lf 1135012671697289372) (lf 423388398255423514) (lf 16712016057))) (node (node (node (lf 1679517) (lf 3293473) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 136355548954736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377247941) (lf 59930162520133)) (node (node (lf 6641530511650192507012) (lf 1089553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 14698504387) (lf 136904835899593)) (node (node (lf 1286173) (lf 10201735192) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 5704933443) (lf 140203907735783)) (node (node (lf 29139809902627) (lf 131953475846196) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 68725718605909) (lf 8523595838)))) (node (node (node (node (lf 1204359) (lf 141303956250817) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 126456320278586) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248559295) (lf 995415378645057692)) (node (node (lf 139273) (lf 3244351) (lf 139273) (lf 139273)) (lf 7315234859) (lf 1035941177416278150) (lf 495453140528414790)) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 14832738501) (lf 15973564586)) (node (node (lf 4228128799) (lf 15436226662) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 120960776315076) (lf 141303419363561))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 125357748158536) (lf 127004935774371) (lf 127004935774371)) (lf 6644359235) (lf 6376087583)) (node (node (lf 5570256915) (lf 3178833) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 128107668906183) (lf 62129454243913)) (node (node (lf 101715094446217) (lf 11274616839) (lf 101715094446217) (lf 101715094446217)) (lf 34638307581975) (lf 14966989007) (lf 16980484325)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 16980074669) (lf 136903761928345) (lf 6577340466))) (node (node (node (lf 7379382255801213173892) (lf 3277077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325256) (lf 136354072559706) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 97926090784102505085681668) (lf 6308986912)) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 1663051) (lf 136904835916005)) (node (node (lf 87421711769747) (lf 15301640199) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813337) (lf 7583965257) (lf 62129856897071)) (node (node (lf 2885984291) (lf 131952670539816) (lf 2885984291) (lf 2885984291)) (lf 34638576148527) (lf 122610245001371) (lf 2072701))) (node (node (node (lf 647175) (lf 3309861) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 139654620758136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670172895966150788) (lf 486445941139456068)) (node (node (lf 1237015) (lf 11274616837) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 5167996997) (lf 136905372803241)) (node (node (lf 2214830101) (lf 12080783412) (lf 2214830101) (lf 2214830101)) (lf 136902151184567) (lf 679955) (lf 140203907735727)) (node (node (lf 29140078370853) (lf 102266795671606) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372703) (lf 6241820749) (lf 17249067231)))) (node (node (node (node (lf 1597587) (lf 1157563659344281792) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 139650460008506) (lf 30239321546787) (lf 30239321546787)) (lf 17248559289) (lf 1826911)) (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (lf 11879686315) (lf 44535120453641) (lf 16040927463)) (node (node (lf 18143619751945) (lf 16107044869) (lf 18143619751945) (lf 18143619751945)) (lf 29140413874196) (lf 1695823) (lf 62129722662957)) (node (node (lf 6375596059) (lf 16644186232) (lf 6375596059) (lf 6375596059)) (lf 279255615845777434) (lf 990910679573102740) (lf 141303419347153))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 138551887888456) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 8523603999)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 7969714099905612644488) (lf 12214255623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913847318) (lf 16040714443) (lf 16980484269)) (node (node (lf 2214846493) (lf 136349643374616) (lf 2214846493) (lf 2214846493)) (lf 16980123829) (lf 136354006106264) (lf 2089191))) (node (node (node (lf 630829) (lf 3162395) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 131956697071716) (lf 128104447402149) (lf 128104447402149)) (lf 117111478853827) (lf 6913040483)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 120410416455883) (lf 132506789404873)) (node (node (lf 120407060603027) (lf 16107044871) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 3422871587) (lf 100067638165556) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 120960977551514) (lf 141304224653533))) (node (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 56629748359235) (lf 130307766132933)) (node (node (lf 2080579607) (lf 12214255621) (lf 2080579607) (lf 2080579607)) (lf 3691421747) (lf 6241787981) (lf 9150666052579048063144)) (node (node (lf 10537361557) (lf 12483436602) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 51132995625029) (lf 17114718415)) (node (node (lf 88253503491431971867082756) (lf 119858981978166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911309487) (lf 8389369885) (lf 17114718399))))) (node (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 138550679928886) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 139103053766869)) (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (lf 102816082649251) (lf 6912860231) (lf 129757943210148)) (node (node (lf 87421443301523) (lf 1572997) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 14027432139) (lf 16040960203)) (node (node (lf 14832378013) (lf 14227767313) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 50583239802900) (lf 62129856946257))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 15436611686) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 778319)) (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (lf 1450157) (lf 468418346611146760) (lf 1071984270166769830)) (node (node (lf 84122774184073) (lf 16912523388) (lf 84122774184073) (lf 84122774184073)) (lf 101167217803412) (lf 5302214727) (lf 13429734148748914294828)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 12953542837) (lf 6308905030) (lf 8892402629997261095088))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447494) (lf 131955623329876) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55530236715075) (lf 139652943790238)) (node (node (lf 29139004465171) (lf 3178861) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 128107668906121) (lf 66527500738601)) (node (node (lf 1269787) (lf 1572999) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 1712209) (lf 139104396091565)) (node (node (lf 106113677910169) (lf 102265856147496) (lf 106113677910169) (lf 106113677910169)) (lf 864793395117523100) (lf 423388948615282714) (lf 17249018089))) (node (node (node (lf 1286277) (lf 3211553) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 136354877866086) (lf 128105521160357) (lf 128105521160357)) (lf 117111747322053) (lf 13060754226330580041762)) (node (node (lf 117108525703317) (lf 1106053) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 120410416439491) (lf 136905372803301)) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (lf 11511025036863824265240) (lf 1080978823225868432) (lf 17114734831)) (node (node (lf 11476983971) (lf 119858847760436) (lf 11476983971) (lf 11476983971)) (lf 11732696719070832476190) (lf 8389369947) (lf 69826438225983)))) (node (node (node (node (lf 1204357) (lf 141304224751857) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 116560715481146) (lf 125905692598437) (lf 125905692598437)) (lf 12953575609) (lf 139103053717709)) (node (node (lf 1695919) (lf 3309881) (lf 1695919) (lf 1695919)) (lf 837765199746654370) (lf 127007486189767) (lf 1892455)) (node (node (lf 711652314142883974) (lf 14228168788) (lf 711652314142883974) (lf 711652314142883974)) (lf 1482805) (lf 14027432133) (lf 15973843114)) (node (node (lf 1302559) (lf 15301640209) (lf 1302559) (lf 1302559)) (lf 9150418326558640242840) (lf 121510599237781) (lf 508967238012370992))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 17047224446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6644342851) (lf 8523603999)) (node (node (lf 3422740499) (lf 3195211) (lf 3422740499) (lf 3422740499)) (lf 1941677) (lf 119311039013063) (lf 57731273498697)) (node (node (lf 101715094462601) (lf 1105937) (lf 101715094462601) (lf 101715094462601)) (lf 34638307680295) (lf 7449862223) (lf 16980517101)) (node (node (lf 12819095707) (lf 12886147096) (lf 12819095707) (lf 12819095707)) (lf 12550840493) (lf 136903762026697) (lf 811091))) (node (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2066251531580122365960) (lf 125358956118106) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 55530505183301) (lf 6376005665)) (node (node (lf 46731190542357) (lf 3342701) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 5436448841) (lf 1957999)) (node (node (lf 864779649611399312) (lf 119858042454056) (lf 864779649611399312) (lf 864779649611399312)) (lf 1135009372759752860) (lf 122610379350219) (lf 16711884985))) (node (node (node (lf 1679533) (lf 3326241) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 138554572243056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7822338331541218279556) (lf 59930162520101)) (node (node (lf 7822122132367603810436) (lf 1187973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607919) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 2214830107) (lf 11274616849) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 5704933395) (lf 132507192058063)) (node (node (lf 55528088969251) (lf 136351522422836) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405471) (lf 51133398294557) (lf 69826371108926)))) (node (node (node (node (lf 1335431) (lf 1157564759124410608) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 131953878499386) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389105) (lf 1135028616763703452)) (node (node (lf 270353) (lf 3277119) (lf 270353) (lf 270353)) (lf 3288703013) (lf 1035941177349128326) (lf 495453140528414758)) (node (node (lf 18143619768341) (lf 15301910628) (lf 18143619768341) (lf 18143619768341)) (lf 30789882757156) (lf 15906480325) (lf 1941613)) (node (node (lf 6375612447) (lf 16107044881) (lf 6375612447) (lf 6375612447)) (lf 34088820293674) (lf 120960776315028) (lf 141303419363537))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 126457259802696) (lf 100617059377319) (lf 100617059377319)) (lf 6644392003) (lf 69825364451407)) (node (node (lf 3025491222364862709779) (lf 3211601) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449485359) (lf 119310502125705) (lf 62129454243881)) (node (node (lf 119307280490633) (lf 11275395112) (lf 119307280490633) (lf 119307280490633)) (lf 279253966913945638) (lf 16040730831) (lf 15906676941)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 16980074653) (lf 136354006204616) (lf 2089209))) (node (node (node (lf 7379454313395251101828) (lf 3162391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750308872) (lf 138553095848026) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 97926681079912863791333380) (lf 51683221176352)) (node (node (lf 83418980732527781374738436) (lf 3309935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715651750) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 102815008792731) (lf 15301927012) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 101553901283135817486237712) (lf 69826572574799)) (node (node (lf 3422855203) (lf 136350717116456) (lf 3422855203) (lf 3422855203)) (lf 34638576148511) (lf 122060556427466) (lf 8389492828))) (node (node (node (lf 385055) (lf 3211559) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 8412670172896167501956) (lf 486445941139456036)) (node (node (lf 30238247673875) (lf 11275378728) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607913) (lf 6241755211) (lf 132506789159081)) (node (node (lf 6241394717) (lf 12214255633) (lf 6241394717) (lf 6241394717)) (lf 101717107875993) (lf 6107586627) (lf 17114718439)) (node (node (lf 55528357437477) (lf 12886392886) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117047) (lf 8389369941) (lf 17249067199)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 13423345736) (lf 56627600613411) (lf 56627600613411)) (lf 12953460897) (lf 778331)) (node (node (lf 1319057) (lf 3195205) (lf 1319057) (lf 1319057)) (lf 11611234469) (lf 44535120437257) (lf 15638257863)) (node (node (lf 252219172996694036) (lf 16107217008) (lf 252219172996694036) (lf 252219172996694036)) (lf 30789882642452) (lf 5436465227) (lf 68727060930637)) (node (node (lf 4228112407) (lf 16912449553) (lf 4228112407) (lf 4228112407)) (lf 12819325083) (lf 6376022087) (lf 141303419314385))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 139651399532616) (lf 127005875298467) (lf 127005875298467)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 84672462880915) (lf 3342685) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 119310502109321) (lf 66528037642341)) (node (node (lf 7969822190145161576596) (lf 12214919222) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253416822489110) (lf 14966972615) (lf 139104396091621)) (node (node (lf 2214846489) (lf 138548666662936) (lf 2214846489) (lf 2214846489)) (lf 16980123821) (lf 1794139) (lf 2089143))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 136354743648356) (lf 128104984289447) (lf 128104984289447)) (lf 125907571876035) (lf 6778806339)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 13893214411) (lf 132506789404841)) (node (node (lf 120409073885339) (lf 16107233392) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 132505178579145) (lf 13503521126143398363182)) (node (node (lf 6644129827) (lf 102266661453876) (lf 6644129827) (lf 6644129827)) (lf 69823216672815) (lf 122060489179290) (lf 17249050861))) (node (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (lf 11745468587) (lf 5302198343) (lf 130307766132901)) (node (node (lf 3691192343) (lf 12214902838) (lf 3691192343) (lf 3691192343)) (lf 3959857203) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 1286299) (lf 1572881) (lf 1286299) (lf 1286299)) (lf 101716973658265) (lf 51132995624981) (lf 17114718383)) (node (node (lf 88255274378863047984037892) (lf 125356540198966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309471) (lf 68725718556749) (lf 17114587327))))))
set_option maxRecDepth 524288 in
private def p2469306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c44778ad70b522f5c07a80c1017e00840e88bf695af15a456b85a697ef25e44ba8569125a23ac04985a90b4e16145eb80a7020610a4069800d103e208443281c30ca904ce09c8133017d2fd62b48b9497df050c4b64be993122fa42b4861d0bc2020c03f864917de25b45f9cac517e31efc4bc4b938142027c1a8835d17252fbe04f809d027a03045eb4bed901226025f5c3d30fd92fa64c4861d01ea2f9e2b485a897cb028c050876717c71cbc3d44be18e9e1e9a5efc5690b092f763a7869497b70dd44bc4bd9877a26025ebc5690b0d2f560df8658973b028404e835106ba2e725e9c8070fc52f46050809d0d521b1c13a8970979f1eec4bc4bcd8c521fa25e5c0a1013e020403f84250f761edc2064bc981fe25b25e3c5550f212f1624186989787028404e823b04d52f061ec8bbf875a25f25dec5e10b352eee2278674977315cc5564bb781d20c9a5dac2230d312ece2c485f9176315b42b78aa697470d4419d82fd1745208e46f882295672acc03e4baf81fe16aa5d6c0ff06752eae2aa878a97530bf419c4ba78142027c1ab8b9313012e960668318964703445914ba392ea0de44c040f7925a23ac04980f701f62a525cbc479172e19d25d0c61d0bb12e7e41b805e973b09cc11d8978973715a45c84b998d8a2e2a548ca9110712e5e22184cc955b20845564b958906169a5c9cb8f12f12e460688586971f0fdc2124b8d81a20c625c5c4510ce92e2603e875f1096230446b48ad91ba22b21e5c43d0a1211d21e4c3cb00d60f2258dc813161e1d1458d4b8786e208ec1394b0f87822c3a5c2c5130a1e1a125c1cad909dd2e0628a846e96fb145423a4b7b96f61d243a58b7c96ff1a2448b474796f61d1c3a28b7d878201c25bdc7e316f30efc55d4b7786be01240924abb8c1a2aea3b9c7730aba1eaa5bac7170d092dce21d859496e3187c32a4b6f87b22c6257bc02b004a1ae457b4b6d855601c25a5c60d153d2d16165824896272d6c47e4a838d521b6c373884d909a2462474c1bb028523865a2892101fe23f4470836506c623d447c89050f822a0c48c48e1962623e407f80fd11fa1f0448c87bf12522c0c47488e10c522c643f48b530eba2d1e03e83e3112f212446a889696272d1407f890511fa0dac3e089190f7e24a449080f5004e00945938125121a2d1c584891516da2474589881316952c4e0dd890506d62c641e9834f04362c4a5b6c0f50ea22c343f483d30b4a0d3c10d869a96971efc4948921102e2c641e98b4b16ca23d25b5c72f0fc52da6241869496cf00a40138b5a96cb08443758b638e5a1a1a59ac52316692d6601580250d962d62426cb09122920be03e882f10992d862aa865896bf15c430f85c696bb1ecc2c44b5b85fa0c6a5acc555094d2d5e3a0807096ab1cb43d34b538eb61fa25a8c62d0fdd2a0e54188eb00462c9c4868b09122a08441dc83bb00e20ef42368925169f1a2c5a6c7170fb12a0e35c8b2712122a0c4864b4b805200941b5834f0f82086c48c86bb04a52d26235868496671d145994b478d722a0c4844b4581fe1eec47e4b438ea22d0632e8694967f120c59ec65d0d312cee593890c967319743a886ab0d2d0b461688090966f18b432c8b358a4a1fa2599c74700e12a0e35486ad0d76245454188f49663119c2ca485d91ba2172597c7ed0a5e1faa42fc8df10bd2cb638c86ab15cd2c6631487ec96270dac3e087bf084a24644948b130c5223d43f482f716312cae2d3852d0fd12ca63ab87e8964f00ac0138b22964b11b40384b238ad21622590c4610b292c7e3a58070963b18743f44b1b8c1e1f8a578c02b004e2bc258cc75112392c5e30e87ec962b188c3f64b138d7600a4012825296230e1c17b8272961f0efc0384b0d8ea21faa584c65d16112c2e38c8914961300ac0148678960f179c3ed487991b621e2582c8090fc52c0e17f8b018052009c18d4aff88d6134a57ec4870b4e14bc34a4afb908e2be646d88a895ef120c2514af58ae218c424385a695e717842e14af18ad61622577c2ff062d2bb617e835306352bae28a807095d3114433c4ae78cba19da572c71f0e42017a571c46d15c30eec1dc807095b3142c56c482583b2210c4228821104a21c441181ff0cbe003256fc6890d0e145c3a1807095bb0a3438a427d82be059c0b2827d00420a04143807109ba024213ec15f02ca1384273807104fa024256dc50d0bb92b6628687e295af161423c844308812b56081810115292b4e4108103108601f2568c1eb0d152b3e060831a959b059c2ec4acb81fe0ce2564c4510b092b1e1118336958b03fc2d44ac38a321c32560c6410c7e024255fc0cb0b0d2af634586850dde0852552c00d03f62a9255dc60b00e12ae620083a4956f0edc54f4ab58e1e1c54157850d00e12ace4228ab180be2abe4128838955b207c0064aab89da1c4a554c0d3154f0034552c05f103e237441b4aa38d7e19da550c84311ba22d254fc73d0e7601c254ec4eb153718fc2eb4a9987b21faa54bc4e708812a5611382291527003403e882311be2112548c825151f211403e4a8d887a1c32545c37702852a260718598950f080c1934a8581d21662541c46b150308443444a7f948a1acc5234a7d93ee0d5c4f04a7b94f6297c53386ab14d929ee53d8a5b0d66297253dc6ad0d7e299253cc02f017605f40b4807f00e1) (q (ReplayFast.packedGroup 6 0x329c5224d058886151c2654d038e321f62680c6f10d0933fe2b88a4099fb1ebc2d54cfb8c5216b423c8cf90376048c32c80470a8e134267cc989121e109440983ab0752292c3ec80710e2e157c3d34cf78e861eb267aca451312243c3548a7f0d5a1ae45218a3107560ea43a1807119e711a43424cf19312243c21288130756292c03887310fb61c342f384e5148133be1d2817f156933b61ab83a713c92d5e14d8ab08e871d0c5ab4ceb8e321e2c3c68ae70a9a0a5c674c2df00fa323444248a591ba2292673c6770cf6197c22a4ce58cba1d4434b4ce3860a0f641cc4ce1953227da66fc60719bb17642eb82af02fe2b640384cdb890616b241bc83d11aa21ac41b88dd10861fb43f482c107c201f459b852d0386336607f85ac99af17f43ed4cd587c2334e31e87ec99a318443078070999f189c32c8ccd8a42169a665c06d00de0f1a664c6ad0d31331e193818901dd331601986889987144c2b04b8b8cba2e2a660c2050d0d0b4602182d0997f0bb43ba87aa997b00bc01985989977283c5068a110ad62b2265cc6e70d1932de15383c6996b251c0484cb385fe0bf44fa4cb192c60242657c17f0bb9323646e8842987700bc019859a97831b7464648d18d3e30ea454c8dd11a11a7e4c88bc117d2211c4ca8607131215a4051809d0bc21614454844308a216ec4c284cb0d3e134a454c995108e181c4c485690bc21614228844b0b0e22a43148be58f7a2692454c115125a024c2d385a90ca61954290819302ea122445488db10d2070a5e0c8470c0e26242b48be9133a2644496809311d61784356865d195e16ec08a8bc10b0a112c2c3869515fa1a642d585a7057e2b54053862b10b701f4082884911aa216a5e0c4791302211c3038be90bc2267465785b70b761a3c4c485690146027c04e8be5134a18a42c285a9088603d42668587018204ec1b9838512f22f0437e4be5933a1a3c05180a1013e02744048c5d0b0e2f942c280c10886133437e8385084a04ec5c783bd07a603d44bc8ba912e92f964048be498bb202462e4caf9322262465789a50cba1ab42b4892d012623ac2c284430896312c57e86990b562b545f84caf8ad218a42c284431896169a5f4c7b717d132b63558cab88a212825f4c7b9132a2fa4654c999134a329e3a88bcc97d330ec4078be5108e30ec3038989101e1ee44ca89a517d218a43798bf5130932963798c569947086c34c4ca1888619d2625c0a3013a11e42418c4a993f1aac33a4b55814602843b28b54990f16bc6434c938c522fda60dc7b30b0d2f8e32e86b118192f064d28813178226945f187ea981f1d3c3874c0b88a2162a5f9c3d30fd5211e03080650c2a303c4c680a3013e02742f08c0b1332211c4d285710c3e2fdc5f9898512da169c2d4847901ea306a620cc410635211e311884718062652423c68f0ae2188c5fb892d01261fa43ac87570caa1fb40ca807d108e236c45485a70b8610c42444c5781460274498808309a2134c22e84969817315c6058c9298af324c4c68c5717ca269262bc62318ad32763db89a497b7028404f83d317822f6c2124be3814602845f14c9b85fa32662b88c978cba1ed264ac4ef0e19324e03080650c3132462f08c22991f04f44b64c8d8146028438b8c8b8eca1e9a644c74f0fd5321e3768aff8146027457f4c858c462fda641c75118e1320623c85a698ff1ad463ec4830aaa128263dc7b90f0131e62b8861f172931de30f8bf698eb1ba45a44c738dce1eb2638c6230fd131be1088c6d8db21a22635c6d90d0931a619a869a98cf0ce456a833698cb211c03e4c638ece200a630c0ff18bf120c2d54c5d86a22e9c62dcbd912e9314e07a813a981f263403080650c2a186462985b1130a15c430f8c0f134a169c62cc483189b1ef44ca4c0f8c3e16c44c285e1189a187c6074c57814602843f48be38e9e2f8a629cc53134a25b45f9c5710c3e2fca629c5e118a53156375897098a725b458c86230fd20b042b8892d0126195432981bf166a01f442288df115e170c2d384f30862135a628c5710b51313e03e884911aa21ac0e14c4d97ee26625cec365173a25c2625c4cb1309312638b8c478bc21f5a622c28d0749310e38c8674988307e44b84c3f81ea16b261ec571158930ee4d08c398bc21f6a619cc3312e1207e2f0881f186f1f6c4d04c1b983604f261ac0f50b5130ce5c3899498631fec3864c2f901a2602613c0a30142309a616c223067530ae38b8c298ece1ea2613c7670f55207e40f808300fe181c3224c25810601fc3244c238e321f5a5dac65d176930861d3897c983f03a40a24c1d8e2e1f5a60dc593099530664c08b8f8142027c4048b8e982f0e144c04bdd88f22f72609c0c1182530564038be49827110c2cc4c1183f22b9a607c72f014602846058c070f5130360fc86789817204c4c04c09980a1ea2603c74f0fd1301638b867495f72bec03e4c038ea21fa2600c0d106352ffe35486ed0df226444b88bfd8cba2fee111869697ef15543294be98146028439787ac95af170c3f484d510431d3c386481f810601fc32489890ad218742f0808300fe24c4477864517d2173c2e887b70f7e16ec5fb8ad70b522f5c07a80c1103e02fc0e88020903f0c3c08a8569125a23ac2d485a70b0a2f5c0538429001a207c410884f01aa2fe60ba865497ef04542b4861d0bc2) (ReplayFast.packedGroup 6 0x12a6a7c4a5094e10a422c4d4d8e461c9402f4d4b85820afc19b4265883a0992548ca9115c935261ef8ab29a8f0bf41ab8d459a821f6a6a1cd150d1935060bc83189a472b143d9833a84cb09946838d2284cb099408789fb039628c44a78989121e2024525855519fa1ef45228483094a1284023844319de0a2c146824904e60b645e387170e321a14521426584ca346213ec94f1312243c32c865b0c3a188c2f08a410bae176413e8cee84cb099468387830faa205a41fc05f118220fa69fc6331a7b15c42d34d2d8f5e19d2132cd0714921e0c08789fb039628c44a78989121e155467e87bd148a1bec24183a7094212944f28443008e33bc17e835705160a341248d2d05b209945e38d3b8e2e1a2a696cd1504d533f64c3890d129a1d3c3bb8a4509061a6c34a8cfd0f5e198c2d3862715a934a62f38a409a0f26244878d2d1a0e1edc5268d29148e0eac1d4807105ee34cc69cc74f179934ce3d285130f5534a64c387b7149a243c4c483ad14961ee45228751021e27ec68381cb1462120c3f4863b129a1fac1ef8cd500fa211446f88390c66290430e890d1686290c3ec871715ca1a1c0b6820f0fb601c42f08d169a43110c2504d1b83561092683c1cb14621bbc37186f51486291452384830f6e2d0c5264ce58ea21ee452243e785fa03fc1aa833a8397072c1c289b306f2279408789fb05fa341c125849906a20f9c52680ff06720cec10d86290fd2346c6728a449a3f19745214d1b8e9e1d4452382f70dee1e9438b872f1a231f6452543e785fa0e4c4c3890d129a1f9468580ff06760ce415e87bd148a347467e8487090a34440ca83e69a23048c08f804f018620cc411c8230019342e3a788030f7a187452280ff06761a4c2d64d07883a072a672c6e51a252abe16f805f155e221a5a2c05f08aa20ec450c8db11412b0615a82b3066d072e68f81ca904b0eac68341cb968a290c08789fb104a26cc07f81cb14920d7456082f71a36291a5cbc8df113d2b0608789fb084a0e9c0dd89e51a420bf418b8d330675072e4128b45021e253c4c4890f0f721edc37c8a45149a072c17b8d28839710941d383ab075204ac0e583a5011633ec688826c904b290c08789fb0932092c4c3890d129a014467282d905ee0bac5238d391582342c3de8a4d0c521e343c887570eb2151c2a98b970206040403e884511be227c67381eb04e20e9c35289e5099a07ec22188250ce92e5e2d485ad0f5e2e5a685ca45129e26244878d0b0e9e33bc573828d03d609241384ac1968a34dc5218ce505ee291c69c82eb05b2292408789fb07261b9452287c3074e279417e83570f1a1f944a78987129a26243a788030c3a2b0452085710b52169c0818693112e0cda69cc7191a3133965a28d3714920144521810f13f60e4c4c3894d074e279417e8ce49a6f1be469ac5b50fa534ce0f58cf499cb0d5c18b81eb04ea09ac37286f704362914523833b19ca0cdc32e8103112e1a5a5a2c4211689344e3a787e71a2534c605d817d01e1344e2d684790d4d33ee0f2821899d7014409d4b45821e27ec6968a4919d626244878b4514861bc41d389e505fa0d5c67d89b301fe0cec10d8d1299f71bc4028827503d6083c18d80c1027607246834b45821e27ec6968a49168a26cc07f835d1a6229343e186e51a46291c2dd8bcd0e9e33ea698c80d101233e65238d0314952d160878d2d00a22d143e186e504e61a846918cf9148d34be1d68816968b043c4a78989121e203440487bd0fe6291c5258a450e322b9c0f5826b19de0a345a24d2d8f721edc40a8d2b948a2934694cca7148d349e02885b5028534962f387d69a43011c02889b301fe0d740914ceb99d6347e3788989121e0eac1d48d0780e211a439b868499d710845218d21149a347c52287b9149a33ac6838d23875a1e0c40b4d21948633ac07a810f13f6202c40688091492291c52587bd0e32291457381eb04da0e9c10d89e505fa0d5c19d4d1f948633ac6538d07948e2f343a78cf899d7108437c8a490dca291432e86f7148e03d408789fb0726092c4a78987129a341c526880914961c6433b81eb074e279417e835706760ce410d822904d60144088818f112e33aa683c6f7148e1b946834d1d844e199434b48978ea61d541f3c07d112e0f9a68dcd031a330eb45254d1789ca175a550c557154201f268ac1eb062d344e210831703d609b2688c1e70491342e32e86770f1a1a5c0f58d0985b233d610d826a821f1f043dd8a4919ea043a095c1a502f6072a087c371021e0d3c10d87bf149a1f04522812b1462120c34c87af19e318a42d3412b8256290c1b887bf149a1f045228989121e1bc45e6874f0ea2291c17b86290e5a33bc3d382850a8e33c40dd865882570dc4087834f04361f04522865d02562f14518412b8f82291432e8371021e0d3c10d87bf149a26244878ce50d2e291c3a782f70dee33bc314828519e206ec32c854708461eaa087c34d06e22624685810f1a12291c17b86eb084a09cc0d381850256072a687c48319f9043e685834d01ea0dc43df8a4d0f8229144a7890f1a12291c17b8425034e0e9c1d4810f146218a466d410f8dee09cc13680510432006c0874d0d979a2932685c0f506e21efc52687c1148a342452382f70c521fa466d874f14621bdc67cc42319f133f667e86949a131efc52687c11a0f))) (q (ReplayFast.packedGroup 6 0x2160428020808b011401040438086008201fc03f004100d601a80209137238c010408981120082020c0410041017e44d805e801b226c006486f913621ba03ec8c100f920ae460882a90db2304436483d91aa20f2416c8d5105920a646a88288ccf236c333482791b6209a439c8db10e5216646d885890a7236c429483591b620d2448c8df119121fe46f88ae90fb237c43f485191be214242bc8dd1121212e46e887c9093237442b46679186199a420c8c50ccd01f6425807c907b212403e405f9082017a41dc83b00bd20b641e805e801b20b4006482b90560032414c8290019209e413800c9a6f11ac3444ae380662b8a44bc751112d2e2e3578b8a95ab00e456a4a9580762a523a3c8130e8d332632e8cc8994b16bc6524d31871634da693c38b1a4d30463588c10974f0d445d34b6786ae2d9a170c09905c10b8e04c82e28387025c0e140d7804e035a16fc09905bd07f601481fc83ff00a40ff410580720412116c03b045908ae01d822a845f00ec1174489807a122222bc02b08ad1156015845488b300ac22c404d804a0132025c0250095155e04d8556809f009402740d5804e035267dc29f19f534460508d109987028c6614b558da62d525c0c03317012df60198b7c8acb028c2b24497808a125a248c0450921124e0228492892b011424a4473806611ca02bc03f00ad159e05185668ac3028c2b045638146158a076c02f01d903be01780ee81e300bc07842f981420be2029c03f00a5073e04f81ce80ab00fc02a411180820442123c043048d0906021824082270104089446f806611ba079c02f01e50bee05082fa839b027c0e6424580860912124c0430491090e021824288eb00cc23a4471806611c223bc03308ed08660188218842f00c410b421580620852095c09f025534660178d30879700cc1e54d11853a0bea686c7370d0d342e0c6861b00de0f42683c051028533f627585d6821f043c1f88ce5149933de275871299db13ac3864ce587a62c6241cc5430a6a1eaa412c7a50a6e1eb23c9c4eb0ef21c320e5c4eb0a8904661aa8aca821f043c5188825148a072c08c87b914921b2c3c9482582321aa44c4890f0d6a1ae43578a471492290c17b881507560ea40388743170a1eb2087c10f10491e4e3b28a468f0b0f7c3f5410f821e1ddc0e5427d80a20512087c1190d5226244878a45021e0eac1d4807104fa292453f86ad05ee157c67b8a4284fb1aa46728a4705ee157c39887ac821f043c4fd8a45039604643548989121e20e45248a7f0d5a1e4c5218ced074e0eac1d489e500e20bf42348d4283971e140e5827d146233f452287bd1a1933f608c86a91312243c35a86af148e290c17b87a507561d0a13ec785021e27ec4c3890d129a0e9c1d689e51496341c17b8a4719fa1ef452687b914921fa431d827d0fb1341e1d68a4b0752262448783ab00e2072c08c86a91a66291c67e87b914921afc5218469169a1a1267eca470232291453f8a4919cb1edc6538a4c8397072c4124ae5841e1a1a0e5c80d039520e64058825949a2f343c2c1190d522624487878505ee0bc45238ae514921b2c35f8a31104a290a3c2c11910721d3c35483ab1312243c1d480711a661e145234ae58f6e33945264a918e5a1e9244fc21b1a2520e63a781190d52043c4fd8989121e20e452382f7102a29241d383ab07522794676807105fa227c51886c514861d0c3d3850f1a85227e3a78989121e157c42287a6907304643c2c785075a344241bc7370e1a142434241cb8232202c52487bd14fd046668c8839148e0bdc6838a49039628c408c838513660de44f2810f13f60d4441b889e908b1cc439980709073072c5188119070a0de44f2810f13f60d441258cfd1a32227c08789fb130e24344a687570eb22a443ec427d86ae0bf43f583df07c201f442288df10723514572426582f21f6a08ccd071492227c132810f13f6072c5188987121a25344c4890f04fa291c17b8425074e0eb41d583a903762794525807105fa0d5c08c83170fb213c414d8cd519ae1fac59b8d48991b323403e427d821e27ec6838a49039628c444f8265130e24344a68555074e279417e835704fa1e2c3c782d9158210941d681bb149619643168a9084fb043c4fd81cb1462155444f8265130e24344a6874f0eb21d5c13e82d90f223464548ccd519ae2a4213ec425037609f244fca4d04ca043c4fd81cb1462227c1a8838506f226cc4f282fd1a1603fc3de8d0f148933f617e89b3130e24342aa878b0f1e0a6456082df110e237c41c8d19174a2b9244fc265075a292c3ec8717113e291c17b842503761d9c40187a90c3a151c32c489f839628c46838a49021e27ec1d68a4b0fb21c5c1d389e505fa0d5c18b81eb0752262448783ab00e21c645218cfd0e1a142434548438ece1cc4272870c906f1f6466b82fd19aa261c486894d10861fac3f483df0c5a20da421c2fd19aa291c08c88430a4a14b4252811d0631210e17e8d4b19ae261c486894d106f01f442288df1072210a132c10f13f6341c5248265148e204c525880d149a261c486894d0c52335c41b83a713ca0bf41ab87d910871f6c2fd805f05360c5a08cccd705fa0d5c6a5874f19aa092c4c3890d129a2cdc03e88451086237c46e8839113e20c43ec87171a9a290c37587a70a8e196432d87e70bf6353c19c83190232) (q (ReplayFast.packedGroup 6 0x5c46144f58f6e13d4521891512aa27a45278af185fe373a27acdbd0ad22bc44f385a709ea16a265dc9cf1b462952578c2ff0ad21ed432e87bd14ce368c4e9452788ae0034451449b886a14842c385850196126c27d8dd089f313e465d44f595e2178c2c385c30b0a029c21884f508a200f42934dc585fe1ed265dcd9f0fda287227ccd9f09f21fb452644f99b3e13e43f68a5889f313e43f68a6289f337143f689f289e713cc3db8d9f09f2283c48089411426277c50885e30ad632ec2c28bd70b8e170c24c844b01a6032c6e14dad9b5a05426e1c5a70b5237040cc87b502a20c0441388609b7f064c056816f02a113e66cf84f913ca27a447c893913ce178c2b585850b8e170c22884530896053c2d385278a4e37043da830b1b7d370632e86611b8522c66b686c98f76277227cc2ff1b3e370452189cd149607e45108a410ae22534486890f13121ed432e865f0cc2375c2f085c70b86053c41388b10b4e149c6e184d70d92113c27c867a9baf1f8c6eac3c1153d374e3dd89fa9b830bfc6cf8dc1122a25545278dcf8bc615c43da858517ae170c21780cb09ea169c6e785271ba3115c44e88a5155a1994244451f87b6147a6e7c5a70936194a6e6c85918c9372e3dd89fe9b8337046cf8dc49b93070c6e3c82d10d537162f1856b05fe1ed4578858517ae170c32e865f0cc2114406585a71b8700f42938489001a22aa6e0c9cf12ce0d4c6dbc7bb13f936d62fa8bfd88a61612279c4f317fa292452f8a55143227bc2b582ff0f7a325c5334bfd89e6200c3a78db71b6a271c50986c70f7e1ef44fa8bfd142936d66da8a431b7b29044f2857105fe1ef43da865d148936d66da89c313d21b1c3df87bd1b4a27744f583051a8536d617f8db50ad60bfc2f18dbd122a25543de8a5b0f6a19943318bd70b0a170c57a8653019613ec6dfc4d7104e22c26dec2ff1b461ef464b89d29b6f13cc6dc8db70c3e28426dbcdb71b77187c4f34db785fe36da6dcc61f148136de30f8db5949e15a43da87bd0cba29426d7c867038513ce6d78d9f09e536ce2f18bd69b5f29d453189db143a368c4f944f389e629244eb89611336297c52a8a191b5e27ba6d8c865038536be0fc87ed07ba0f6c577835f0a3f15ac2f186530caa2cd441e886b038605bc2e344f389e6283c4a0897b1422178c2b58c710b0e171c2e185a90fda194c32a8175015206640a8851f058236b642f8a8e89e713cc6d689d1139a270c4e782ff0ae224d447a896f0fda0f741ed85e30f6a161c2e385c30cbe198432980a90a3e2a4a6d6c36113ca279c2f1856b18e2171c3f6814d07b636b2279c7ed0fd20f741ed8dad05fe2c0c27989d1139a25bc49a89cf0ae2169c2f185c30b521ed429685850b0e10ac0538661152536b64f2893912e6279c2f1856b0b4e161c32a85c70b5214b40ba80a9022e2a3c42880d489e71fb41ed83dd0fd20bfc4b38a4312aa263c52785710b4e178c3da85c30a5a194c21b84f3151e21fc26b4dab8caa2cdc2fa8ab29b5327241b089e09b4f259c5124da59b4a0d6c1b089dc9b4b270c1ab89c49b470d844b34da183f20c5a6cfc6290c3e29626cec305066d366e13f87109b33179c52a4d978a6a14fc26846c393921b0c5144d95851a33ba6c9c92112c2266c53689bd0caa194c0e081bf1b23154c2a68ab29b1f12e425e87a69b1b36344e28365135536361ae835b134d362e1b2804904ad36262f38a589b0f298c36389da9b0b1d0c038846d0d15360e16782d303d136065028a191ada29d26bfc8450e1935f6047853b0e2a0a8c1474d7b8a7e14ec2204d79836a04426bbc53f092d35d66b88a0a9ae70f644fb4d719ada27da6b7c1b102d133160188cc49adb0f643f64bb594c6276c5358bb5141135ae2a187811ad3022c3244647806200bc19346438c8e02343214d67811202143244d658f2a1e643864d63836a044a6b0c6c30d9a297a02bc09d00ad357e23284ed0b361c3415185dd0e6e29e26aec5e7149d356e00d82cb051e018c00a4d5993fe259c4ee4d57936a03fc4fe4d5592c618642ca49638b32062c2ca481f903e18144b14d53853a1c3a6a8c5e71185353621e84611929257e00d895e9a9301b40b44d438cba088c688c7b50d3233ee2d1833a992b1c34151874c96871c3c4b5c68b129f07944a7496783f22bba4b1c5cf0c120a8c038495f81c6256e19382ab042d255e232895389da1102151c70d05461c524a7c29f0429252e546846d1929251e0fb8ae6927f1aac5a14021923e008249dc90f127d24de483893a926723fc49b4931924e24ca497c923126123be495892e91c7242c47148df91f6237a46ec8f311b9236e48d88da91ab245c46a48c991ee2322462c9031189230e48988c2812323bc04848c191de2302457c8ed115d00fe016803e806b239401a489b8046226a4a1c03119f5239e1618d1080af00b402b4053805a014a02ac02d00a9013604a804c80970254025404f812a013a026c0370099012e01b804a809f00dc027409191ce024200cc0190121005e00b8090802b0054048402192be008249fc94f004124ee4a38020926f24fc010493392ce0082498c963004124be4b5802091c7252c01048df9276008246ec9330041236e4ad802091ab255c01048c9926e0082462c9430041230e4a98020918324c401048af925e0082043c0870041) (ReplayFast.packedGroup 6 0x1622127cb4b05fe16fc7258e431cc6396c580892717060c6c06889671cbe398412783dd07b618a415dcdd5038636aa127c2ff063603440658b83124e2c043f587ed0c5e18b415d8e4f191a2a3c4188865110a2e7c42f8e290386054c32d839d0a9e154c0ed804d05c2093a15dc2b705760afc127839d04a2054c3688861106a0132736c0950132095a735c3971cd309dc3874e67856e0afc1284e5b92ce396a732c2bb1565398e17f85bf005207e40f681f5124e397c7308e571cb21f9c1ee83db1b5637540e180d11c9e2cd45a986530bea388c41f88418f6a162421788409cc323944968b7b12a939663f6862d0c5e1fac49381ed00520bfc72c81f500520bfc7148a8f05760e5a72fc8ed01262dec4c74e59957e39642b685851cbb10bc3da4e599052209c4318c6502a6396272dc923133a2dec52f4e5985760e7272bc9270fd21fac317862d07b6393e6468c65151e2e7c7148449157e209a725c9c90c52392a55fc56f157d11262b684490b0939362c284430d15392e17f87ed07ba0f6c4bf8945120a249c5c18dab1baa2e340e14dd590ca219c6468e2917b72cd43294b4b97b62d2c1a98e5106a20e4c5e58bdb06a639341e08e4b153d2d2e5ed8bcd16962bba65cc1470bb12d2e0f581f9169637543f183bf17d22aec01989170d1a32e436a891f0ea2246a5a5c1f90726386430e8e4f1696395a727c06100c60f1a5a5ce4f1696337272bc1f903d628946fa86869cab1d445134e1987261eec6ba4df5944a38643738751145137567278df51ba9394e3dd8ce09ca31eec4fb4e4f8e6a245a726c7e3077e2aec725c7bb11fd392639a87e29c8f1e343c582db1b213916141870e9c8723dc4b88b7897b723dc4b88b791391249e17f80d306311b0e0a68bdb0d86249c53b4e338032005402149278c5227645398e3314c2292c4ec83610fda0f6c1ee87e91c4e16fc4cf896505fe1a0c18b831903da249c7228e43151d391642f887d04f20e6c0548152924f1fb41ed83dd133e25940bc817102ea0e6c32b8279166a21f454746838e9e268449381eb063603044a787150e1e139439c868300e218242cd4e4396a61d5c5348a6f1c771cb471d4e3f9c7e292a720c7390d1538fe221846b117e28f40e1854f1c7b01242534e3b8da61a1a719cda314e538463e08a688d871b0c7194de98e36154c3c54ddb83f21974608875d1c211b0e6ed86c306c237a26fac73513211b0e6ed86070fc60e4c36189670e6a181c61d8df48d87181c3f182af0e2e0f1c0c4859b08861cd43978a250d8638e60fc867a9c6b0f045878ad90a2e177471a859a9bb7181c61d8dda97b705345ed8a771bef18a46fb4e3794de1d445344af186a62bc245fc925133e195432c84fd00be22fc3014bdb87262f6c4d28cdf14992f6e5ed8e3299bb33743f14e33921e26245108b7996f2375a5edc39317b6337e30387e30e6a337a5edc6070fc60abc1c98061078e2f6c58c4cdf8c0e1f8c1578c3b19be38cc0c4807115b2177471ac0bb1add38ce15786071876165c2cd85af0a2e11c4038843d195d38c63e089ea9c5f199454945eb8bd62ff2716c1eb1c571cd43454e298bf217d45584e2786c22e0e17f8b828b030c6c3d785810cf138963a88a989c4707b40fa8bb09c43178c2b58b909c3f17845fb4e1d8ada15bc5564e1b8bea380270cca250daa289a70bc56b0bc62b2270ac579104d384e0fc865d18222d4c708c679151e140c5584e0f8e52017c4674e0d932625645594c1383f219e4609831a9c1715dc3da4e098442087c5494e078a8e194a702cc8d1139380e2f28e018a9e194a6ffc1eb0d0d377622186890d0a0ab410a4b85970a15825c1c1f5062d1d2e12b825503a608ba28fc8a5113913ce39a84f319a21f8a279c74b05560a84345870f0e26119429e8b82829b367c2798ddd0a3e292c52b89f112ca267c53b856902992bc63dd8a068a3f19a46cf8dff125225a45268a5915e227ca0a6c5e30b0e171c3f680d1029a147a6ffcd9f0fd21d3c39a870d0fc62b646fec18d0c2937ee2b485a69bf3178c5fb4df78f7635b45034def87b22b1a6f2c3890fa5378e1a98ac69bc30f6419c4ddf958a280a6eec57b09e619a46cf8ddd14ae27c44ec8a770ae20bfc33387b49bbb377c6e18ddd1b3e37bc3348de10af6199e3f683db07ba1fa43d785a70b5213e401e84350d2214b46e88c6503da199a279c643072613cc6f18de514c137d64c884f49be70b6c3c74de5922e264427a8a249bc7190c1c984f30af6367c6f28a5713e2276453b85711bc537966ef8de51bdf37bc6f04df187ba0f6c5594def85fe37b62b887b49bd71f044e94de99bce28aa6f2cd9f1b8637946f0c913131a37826f2cde51bb9378e0fc8de29bcf248c4ce84f49bcb07e43d7857b1bc71fb42d38dd10b51378627a8a229bbf25d447d84f513c1053e0a78aa69bbb23dc6edc97109ea27226e8c19f09f200f41ed87e90a5a20f442a886b1bb6171c32a814b1ba1376e17f85e9063a2bbc053835f01ad37662aa84a49ba3070c1af8aee9b8724ac4d284f5145d32ee01e83db0fd214b457d848889f3026c04b865889eb375c3078b0e89e713cc1e984f909ea283c48089411426277c50885e30ad6187c2c284510896161c06980cb0b8e370c2e144f589ea373c3db8dbb0c3e32ea6e7c61f149d36f64c68019002a)))) (q (q (ReplayFast.packedGroup 6 0xc6a766cecd049e1122768c2ff17491126068835f05fe389c581831b03da112401c8037024105be0a6816f13b218a43f48deb9392204c4ea87511bd505be0a686290fda1fa41ee83db0e9e3b445258989121e261c4a68a211026291c3ab8c8d10ca05ba768c4f90fd23b3c5398e999456204c53687511d3105be17f8655038605b40b78a9f1cd20e6a767c7ed07b60f741b08e271d962c0c15d86550ca625944a281c31026219c4ae855315613b3604d80970cb53b2e1b089269d9326fc4d7881313753b1e3ec8295072d37ce3ac8df28d930f741ed8a8e8333152c23f84a4829b06644f986c902993b1659a852d0949251e39289469bc30c146f0414d833227bc0a689f317b627944b9893911f2270c76386291ada1fb43f48cd713ba0f741ed874f0fb617ec7648a8f15621f6438b87250e420a6414d8ec513d227b46c5870f13c6253c37486869d9327cc5a98e309d8f26a45ed89e512e624e44ba88f911f61f6c2fd85fd0c5235b43f687e913ba0f741ed874f13c20dcc73a8ab105221f6438b87250e4227a44f6870f129e1a2c3438d8508d61b4c0e480e700ae278c629cc5313d53b1635486c70da227a45a489e29d87141c2b04ebb92ea005400c801711bd1b2658c83d90d9106660a681991d763b066c487da9d7706640a68ebd1d760d4c0cc814d1d822c1c6db4ec19d760d840a681991d7d34a62fb8d289d7f36643ed4ebb8332053475d8ebd960e273a75dc199029a3ae45838e639222262c7314db189f2093c32a8c8d02ea36c275ccb071ce13ade0c381449d5727fc3e08a5a9ce3262c4888e709d4329143a88a469ba72f6c5838a408333374c4ed819906a60d8473dca090f7629d20cccdd313b616fc0a68eab1cf502b60cc80ad02a539ee66b89a312521f6c2fd8b83107e220c57781ed05fe0e641cb8ea11cf5048e3ed82ff063203045c18a4d12ce298c66b89a3125217842fd859b107611ac4298399147e39ec05481990322035c02481229d57374c755814c9d6b1aa43444eab93b616fc3ed8cd70bf63aaa759c7bb14113ac60cf819502453abe0d18627151d3ab632e86b10cf13aae4d1892905fe2bbc5c181ed107e220c753839b033639ea754c7db19ae17842fd8a4d12ce298c17f89a312d224a45778b83063207b441d883f0182214c441859b088611ac51f86d11d52035c7428049094610d421987b49d5302a41cd8ea7857209e26e9cdd316313a9600b88c89ccb1f6c3ec85fb05fe2bbc1cb87eb05363992751c017125d2d9e5b388fc9d4301dc13c4e9f930e24342df8a4906c2398e17f87db19ae0e643f685fb0c5e39ea6e9ce63029a0f646e989c51d3e1eec4eb4e018bf63802149c1d5052609e274fc5bf1cf20d441b183db07ba273474ec6290fb61f642fd87e90e2e335c4d38629139224d447b88f512e225bc3a78e7515620a44390872513aa2744386870f09ca253c03886870392039c36986e913a6015c4e58c5398a6336a745c52d020b16b42d380b1020939e649a88f512de0f6c1ee82ff1cf21f6c66b87d915de0c642fd829b018618a4558882d173e20fc3f48a8f10c6212c466875702a61c9c1cd81f304f139e649a88f512de1f6c66b87d915de17ec14d8e969ba7398c0a68e8b1cf2374c1ec835f06a21eec4d585b30fa61ee4500862907b20d7c4d585b30fb61f642f087170b2a1fa43a7875114061c3454686e70de613942384e9b814e15d42d44e9795623a5c5474dd387b2374a74cc7c114cd39e60a68e631d160d84524835f06a2357e1ec8a05137a18a44cd8961133a24841ed83dd07a616fc17f839319ae39d43ed87d90fd239e42f085fb0e2e1d3c55882950e4a0e6c52f814702a6357c2ec85dd014a1c3c29d892f03ce0a241a7810b002d3a2e74683d91d161eec4bb4e978c5a093c59a8e958bf6372432c4025804e009447081209d271eec3dc8a009d2313942b04e8d8fb617847468e8a9d1f165c5244e8d85fe266c4c38967131e025404d83190182166c221846b13061b442534e8b85fe2c042df8e718fb617ec66b83db07ba0bfc5778b831cf607b441f8e71073539fe1ed83dd1cfd3a2601e80390b593a1e23585949d0b2bbc5c18e8383da2a9a740c575015a16a273fcb8315622a3c3168e749cfb11942ca4e7b85fe2e0c18c882d0152218c0a94e7590ce39d45474e7990c6217441e88651cef18b473acb3503861962739c1950ca939c644182789cdf1f641cb87eb0e2e303e13b8c0e9cc72f6c0a64b2b8c762caa730c52d0b4d384631d8b5297b717dc3ed424f8c5a2f6a0a6c14d049e384271ac6070fc638d466e4e5f9b22194a72cc9ed0ea227aa708c9f11c222782224cc8d151e38a42248e4b0b0d112606780c5173e11244114e578cc2197c4114e1192ea23ec5bc4af18c522f9a361c6e90f49093e0a686c3049e276453b8af11c2226fa725c56d0ade208a708c0d106be24944cf896505fe16fc4938b83063607b472c8e5707ba0f641ed87e7140e393c5a98e109697079c1474af193b22d2c1b08af114e52d2e2df89d9022a24944cf896515de2e0c49381ed1cb2395c1ee83db0fce0aea127c6c3029a093c5a54e438e6a1a1a5a5ca2f134a24ac5bc424f9696093c72589d71c8636a2725c24f16960d847258a2a9cb7192c2504e4b933a248c5bc4dd5905e31944558859020a032c2448dab88a2) (q (ReplayFast.packedGroup 6 0x3b3e1b089a512560bfc3038b0f063211b4060859a8fbf01d44ed8a750fbe3b266d18a628fbf01d453a89db06c229c43668a7705fe05346e387df15a20c5a6e3c44308d6371c51f4ec58cba29aa567c1eb159d3afe15a82549d7b181c2cb4eb98a0238e20efc1df04f13aae38f878a9d3f1a1c34586ed08dd39fe1af8b8c9c331f04522407580ea39fc3148e189d3b11ac2cc4e998ae6169a73fc6291cfd0b7616e87210f1939fe03a8e7f0299364604d8d909d1b23343934e7f9ada1fa440a8e7f0ea23a4a745c4f9189e1962744c7db19ae1f642fd8725173d39fe6b68e798f76280a73ac1410286060c0e64e7188f237ea732c43509111f7638687dd0bad37ae0df8ab29b8f155471e4d5f8f82289a15dc2bb0bad01d603a8dc71bd6371c03a8d5f1d7d398e2358e5f8dd238fe39686849bb30a843874d5f9b8e01d44eb8dd906be0d443148d5f0fd937666ec8deb97b629226ecc9d71bb23afa6e3c0751b8e0d846f58e1397b627326f5cdc706c201d475e83610c520d8c1a887ed07b60f7474e4dc780ea371c75e893511ea25bc2df8e790fda2cbc3178cd71cc9371e03a8bdb1b8e37ac5838e9f148137ae6e98bdb1d19371e03a8dc70c4637647388e629bb315ec7468b189b8f15ec3f68e8d1d7132ee345898d929e1c4a474c94f0d0d22fe2fc80d317ad212624c855500ae16dc47486588d07110c715424d8bd20932333c6550ca6064c0e185531b8d13de2aa8bf702ee1962126c14b0b8d05be2e384f70b9901d60a683930c521fa403a8a731d32360203ac62900ea15ec1268965133e24944ec86671bb20d844cf89650fda0f6c1ee87e91ada389c0b788bf038621944248e8b1919199e12689d906c2053440b8925133e259431480750af6389c768866714ae26343f487ed0da201247018e748ccf27641b08ed10af6389c2df8d6d140e24944cf89650fda0f6c1ee87e905fe1f0453486bb16a6384c364883d14c22ac4435872d1c7e1a0c345424d8c521fa46b6814d049a37ac4e242bb83621772126c0750c520534333824d0576053403a86290cce093465d4dd986c21fb41ed83dd02de39fc2f28655049e313a65dc7ed1bb20d841ed83dd1ada2c0c0b784f91cfe32ec41e886b0386374632c84fd0ca932ee3f4852d166e070c4328849020909361268dd91976190a6d8c6d100923b126d3c5010ca532ee1b087ed0fd20bfc764860709f20d847688b031c4e04543648ab1197636c42de86d10a9e16542218e3c9977181c1b08ed11606389c1ed83dd05fe369c23589139082166a126c3611606389c3f487ed1ada1e0c36687570ea2206c3218e8909f23b441ed83dd0d92364455886530a0a1e4427c8ed10d920bfc12680c11225093618d81ed049a048407c88230ae61ed421a85a6922713e43648ab109e2181c61d8eab0b35199e31487ed00ea15ec17f814d1cbe244c15d8cbb0ae21ed433385a70b5207e46e842bb86c23a245818e2709f20aea489c3610fda0f6c3f4814d1c4e2c0c76884f9122632ec76c8db10da201247628e031d9d3b662bd8499131932ee511881314a5263627c87ed07ba1fa417f85710f6a169c333865f0d2232ea489c3611da22c0c71387e90fda1e0c3ab881b1d1213e41ed83dd1b221b243298ab10bca13c4489898d161d397e1b087e90fda35b417f86071876175c2ec8e5f022a389c5818ed11a823b5c2cd85091db21e0c36687570ea2206c7448eab888613e41ed83dd1b221b243298ab10a0a38f476d846b1c723aaa76dc985161d3b666ec87ed022a3b5c2cd84f906c23b445818e2707b60f743f482ff0b7a11ac6d38ec98a5a2cdc2d681170631369e03e88d71d92369c52e8ddb0ebd369e1b088131b4d3b263638ec914b93b5e0be80bb01d93b2636386a910261cbc5a48a249ceb3b146f84e5f89f20d847448e5f1606389c15dc7e90eae1fb41ed83dd0575397e1b087ed07b60f743f482ff1d923a247138b031a8216c46d886d102de39fc73a8e5f0a9e21943298c8d0a0214b4250416f8fda0f6c1ee82ff089205ba72fcab10386153c32c42bb857620f4224886b1cbd3b563c5878f05320b7a6ecc95d1026251201bc03d006e37644a44ecf9562221c36482e100760952766c9f71026280a6d8ca1f102628e26c9c3d9044636726a0c6070b2e2106060831888930bfc6a042bb8fda0f6c1ee82ff02df36c418c4075829a05bc314807513b2272440989d50fd21d444e98d6d0f82271203ac7ed07b60f743f482bb06be01d45258989121e24344c3894d149228847138813148e1d5c7688a8f156213c4587407586be1fb41ed83dd0fd217e42fa807514e624844b0899b1456204c53687571b2501d6068835f0fda0f6c1ee82ff1c4e2c0c18d84f903f207b4224883f00ea2d4c711884085771fb41ed83dd0fd20bfc15d8a4b121a261c4a68a4914420d844098a470eae20f44358e271a82397e0e18d910cb10aee3f48d6d0bf20aec5398e9914090aee3f683db07ba1fa46b683611c4e2c0c27c82bb12ca24f44a2881312ba1f043a889589b272a3c5c18e2882df05341c9816f0c5235b46c089c513f625dc6c98ece82df0bfc0a6816f0c52364c4eb89cd06c62e326c9c7ed07b60f741af8d93149624344c3894d149228847138813148e3b4472f4d9386be1fb41ed83dd1d9a29cc5158813170604546c94ed383da) (ReplayFast.packedGroup 6 0xc43de8f9d064e236c1bc837b074e232446e8903044603fc5bfc30506751db60178031083a0c9a033c0130022003c47f8f651f3e1edc497808b005a00c403386a900d2247c3b688db04921aec47b82f704dd01a6354803300621afc5bf40678022004c00787b7125e0d5c17e83fb031e1d3c47688e500ce008c0348cbd121e1fcc7d385e10c2a2e4455f864111e6071c3de88db1a3a3eac7d281b89f5734740e3818f11da2394017802d00260044011800f035a059409d8903070a2324111869b1b3a3ea61ea8f4e9f4f0044009800f07f6019c5ed89310fc60eb418c80d111e6071c3838f55118605ac30f85a901ea1fec0dc4f558c82175a65ec7b7031e1d3c65e8f5511da008c68e8fa711e616c44858eed0906189c2d586950d36198c56a4fa78022004c007892f06ae0bf447688e50046045407f8ac50b7a3cb419d85ab0c4e12641118f4f191a030c418804f02413e9607a8f2d1e9e16aa7d1cc8d1dcd3e86241890a9f3f23fc3a78f65031e1ebc4768033005e004c0088023001e00c43db87bd125e236c2ba85690ae215cc49d88c30b36181c2f089310fae1c5c34589170d5a1a5434b848715293e6e0098011001e19047cd4f658efe3d927cec35106ae191c47d4f9b8ae2230a669c3dd19a52d463ab8b5089fb13ec27e8bde9f3318ec5944f9785b2151c3c843f3846e0fcc1a74f95951e3e4e1ef8d4b0fd53e46145870e9f1f004c008800f0bc217dc61d893a9f1b15c42b48f8b918624ec7c4c6070b353e1e33687d69f0b1ed47c1c6710b113e062c1831a8cdb1ed433685849eff0c6c339858a9efb00b40188f769ef71b1c0fc86769ef306ec09d4f7785ee09d27bac72d0d153dce32f866115593dc60fc831a9edf1efc4954f6d8f5e16227b5c1450282069c0e64f698e5e1c327b3c56915913d963be80909ec71a6407e8e089ec31c640104f5f81a63d76229844b154d3d6e2b48ac49eb314ec2ee4f57835e10227aac77712353d4e39c873700e13d461118663067604044134f4f890a121c5494f4d87860f140384aeb8fc60f0c1e28aea96db1f8c343818d16d93d2e0af85dc9e931eec50482fd0f7229ac1a88a2f07120e1c4e089db01fe30b27a3c0d10b113d1621d84969e87189c66c4f41952a15cc2d54f3f874a0a841e84f3d85420e9279dc2110d0d3ce633b8f378f620c5a79ac2110e721cdc193818900e12a960f98aa49e671c943ec4f318cc20c043da4f2f807a2ac429581a3151d3cb619c82bd067511ee2b9847b0b553cae061830306312c962cb8599031a2c92794c01700320102793c63716a53c9601780330b393c8e22185949e43026c04a84a713053c7e2b585c69e3b02e40764f1b85ea1ea278cc5730f693c5e35f89d083b307640ff4f158e321e2a607c397181e1faa789c5051d1b20fc7464f118be217cc6f84f0f9ada280a786c4ad087611c2785cefb151d3c262418a309e0f03042c44f0583f2094a781c09b01321e3a780c3db1dd12c7e3a48b1e9cdb39b40fc898e9dff265477ec7c112f1386670c89fa9df7395c3da4ef98f82299277bc031006638aa77ac03d007216aa779c83100993bc612b825305660b82777c7c1140d3bb62418eeb8d2a1ebc2d348b1824627cc31488b09dd31d643f54ee798a6335c5cf8ee58bf61c7c3eb48b18246053445889f29bd715545fb8e010cb217f46f54ee3914220ea770ccd71c022e7a629c7210fb1053675487d5024627cc0a68819102e18a43f6862918a538c614d87d898a70f644ee83db07ba1e0c4f78973127225d447c88fb138638c424c805719ae1f6c3f48e010bee1d3c4f28ee113523a5c1b982910fb21c5c39289e90e1e253c3438d850da6039c0e48c529dc323e44b986d11272335c3ed85f71c021fa40248db10d923b846f88b9709061f642d384a30e4a15cc22c4e318fd2278c4b9893911f2335c3ed85fb0bee2794718875b1be21f6438b872518ea27a2718c3d91c622772770c3db07ba2e2276fc8d90ebd3aa609189f113e6053458c89e1102627b431483d913ba3aa43f44edd8cca087c34b48e98e6a1b5c474870e9db710f4765c50908e13aa63a88e309a6f17643efced70b35048e0a6807513b61f7c0918a751a6e0d4c7594d3793b63b6c69b8dc797b6293269bc9db145e048c53a881514e2048c53a8aef03d60bfc18c80c11a6e28fc36787db0bc23aa42d9859b1b8e2702754c5e10b2d34de3768d3682471f6c1b08bdb0bce3aa409147df80ea053453b87df1d0b20445174e23890612823efc07513b629d41b087df1db5212632981970cb51f7e03a8a77029a3b3c03a8a770fbe212453a8a4d029a388c40d4e5b8aa6140c3c54e2394ee276c53886cd1d961cd41b089a5134625a4494892b05fe2c3c18b831909e207ac0658e231d0a1a2c3da8435088611a42c28e5b147d212603a814d1d9e212276cca8d08dd39fe2b585849093206c53889db14ea293473f89c106c2269449582ff17ce03d439a8b0f083a0c5c42481eb147e11a43454e7f85fe39fa3efc07514ee05343ef8ecf902628ba764c47b1d311f7e03a8a7713b629d43ef8ec900ea29d44ed814d10363b3c6cf47df80ea29d44ed8361029a206c53b87df1db23b6e4b38a629db301d44ed8ecf06c2389c03a8a5913b629c44d1896912520bfc2b8824d0f6a16a42d384350cce179418c8e9b1d09))) (q (q (ReplayFast.packedGroup 6 0x16a40cb811e8c8f0bf4066c7bf1265019e0f98301063500ce1fb802f86e20d3a016c0ff023d008e37a87d280271dec7c8400f80ce246c0078906802315c430f85a6801f003c49587bf00cd003e019891700260044007802d00ce0dac46f837311ba23b4472802311ee1fb43f482c1005e230c2b88c6d1e62169c07e80f91e9d00be019891700260044007802d00ce0dd4497836b11be0dcc46e8371119207e432e802f1ef6384447b8ead0a0623b401186470d1a03f475a8cdb0b5a2f9c08f848508aa033477148f780260044007802d00ce0dd41b5802f06e20dcc46e863b0c6618f446186478066245c0098011001e24bc32e88df119207e43568067065223b447280310d1a191c34b87eb0edb08845a3468d8066245c0098011001e3ccc18f893101a21db2323c8ed11ca00cc48b81f90046376c034c0cd063d00c63f288b0805b00cc48b80670026004400789070f7e1f04323892b11b6237c32e802d07a60fac48182ff0fda1ed42b485a1187624ea016c013001e004403387c111b61eec497864711be1efc4958907005e00c4498806911ee00b47e940698066245c0fc80688063004c007801100ce1f0446d8033122e1eec497864711be1efc4958907194e247c01688c918221a3438b80f51faa0d3a016c033122e00b40188f7d05ee242c13584831e491a3603387bf1256004c00780110f82236c3dd892f1c22191c46f802f0d1a329c7d0468d8022003c009864711be019c3e088db0066245c01789670f7e24ac19488ed11ca08847eb86930d1a1faa7ebc013001e004403387c111b61efc49588ed11ca008c2d585ad0ae618f42ba8e089fab00444914f7d8dee3df27e9cca700413e8601989170d8e23b401181f91f163ccc66b8251107e222417082b7056a1faa3b6c76d12753dbe2f685849877004c008800f18da230c3b68c3b187224c2636c57118d9111e223865f0cf13c9610d8cc89947151c2664c6d8c6616a2623c831009523ce2b8861f0b5100be48380130022003c62388db002600440078fa1127631b449783510c8e237c1b188f306c223dc0198917005a00c4356865d005e16c47e9890b05ee120c651826a805f003c00980111f4224ec636892f06a2191c46f836311e6019c017802d028a3c940dd85e11ede19527e9c0130022003c4978033122e1974356868f005a00c42d8890b0df6120c65182709fa315044014fcf8bee2f7a7d0cfa1120d3dbe3148f6e9f43004c008800f1f42237c5ed8931075a240c17f8033122e004c007801100ce1f0446d8fcd8cba3ef62b487b49f43004c008800f077a2f6c498491b8f82246a7cbc5690b553e3e3318665104d3dd62eb8ef78a861c3275ac195032e1fb2662c2c705f5248e12182d31f7900ce019892318db1eec03340338066246c623c7c100cd00ce0198906921f0c0c3da403380663dd448f4069875a2bbc48140338022003c0098c4700d2232475a8067006600c43df868b12561c5c3a8878b1162243a623c067005e00c41b58326921f1d4448782db0f19243e033832911da23943f58b350d1b1fa40d18b4680d300cc0098011001e00c40348ef70d1624c438b8c47187501a666286f10f8a243c2db8011001e004c63688db126e3e5c010806900ce0dc4017802d1f1e23cc0a080f50d1a15a47d085aa9f1f004c008800f1f9a237c5cd8ef71f1e24c27cbc06706e21bac7be468d806600b401886f10d1a09d426987171f2d3f36033802f00623f2e1b6832698db00cc0188c6c9f930c247e3c56f0f693db62288f6d17313dd601980311ee93f162f687da9f8715ac2f6858680cf019c4834fc18aaa1e3a7dfc87303fd3ef6165870e95730a2c55c4fbb82060ce2741c1f51d053ee631d847f0b4d3ede32f88269f6b05040a28fb3834e044a7d8c28b07493ebe30f8ac49f5b03447b84fab84460f9a7d4c5f718453e9e40a86f30fa53ad601980311d693e7e0fc8f9d86ae3e6e17e83169f1b0f8419c81a10fd93e2e3918e391ecb14043eb4d6381520542033c0671f1e358a739c3e101f60ce244fc89f0675358e3ed80669a7734ec3eb406780ce004c008800f11ff0eb4498476d806600bc7c4406791fe019c4818b6f1255103e1ec8305159502462ff87d680cf003c00880130eda23fc0338f9d1ec9019e008800f0026103c30e88ff00ce237407f8033005e004c008800f158a2f9c7c540678022003c00983bd11be23fc207861d00ce00cc0178e730f7a236c6b18f9f1f3602441588f8d1f4d3e2e2b88f8a9f4f0bf447688e5004616a42d3810302023d3c7d2c6650f693e6e008800f00260ef446f82fd0c3a23b4472802f005a008c0c781c71f3604ec2d485a7070a040446483ad062e240c0f68fa89f3f00441d68d7c9ce700440078013077a237c17e861d11da239401680130022008c00780310f7a236c19b8339043608a41118227020604047a788f70b4e0e141358f9b0ae60bac048851d1529103e03388ff005e00b40098011001e00c420788df05fa39cc40183d307f20fec3db892f0f7a044c7ce88db04920cdc19c822301fe23dc479838504d6106c09d4f658f6e248a739c011001e004c404876d8eda24c265ec62b1ce523ee08185a88edb004c008800f17b61f6c49d85e11875103e0178031064e1db4207880280cf23fc03388fb0026004400787b7125e00bc0098011001e) (ReplayFast.packedGroup 6 0x261405180a10bc21f5c38b86290fd21d3c3d38aff133130262218684914f1cd40eb8995024203d4453808100fe020c3428687088607ac6898ebb191e262460480c1063d323e04f809d0ad2162406080d1191d344e3438685088603d404f809d0416344c4c485691e471624060813d202625b2689c4651182038c604c5971d7a211a453c09f013a3022090c12115e2262211fc145028602e408941218242075c4ca86290b5216b43f487ed047e344c10d8cfb1df908fe04f809d00fe0d445ce823f12da00740a187c1022504860f7898503ae265445386d313320484578898915fe16525f7c7351341048609086290b512bfe2f08c92824318a40eb8995114e15a44c484650cfa1b4c4cc86d903de26143f4874f0e1e048470f8596824325c40608aff12da0d94024812095ff1f9407480dd11622304146897c914f1aa40f780651322234431487e90e9e16a45f387af131216542218471180a2a320f7c1d7132a24b4051809d11d6126457f89910c523c8c35486e50dba25c44cc8bef0b5a16a43f484790f5e15d42b987570996122422188a70cf207bc4114bef83ae265457f8f230dca25c404f809d01ea40441a8836517dd404607a89950dba266437289710d5218a44c8892d0146027c04e8093010201fc4758083203225b409e80c10f8225e408181012022110c57584cb08f2169c2b487e913121d643ab80e9151e3aec0338822a0230304040807f010640442c4898901d23aec0fc900aa0332654809c0ff1df94046496809311d61ebc2b987e90cf21d643ab81ef15253c8e0eb8aff0c5226444ca80a3013a019426884d308f210ec23a823f0b4e16b43d980f51e4625b466c8efc9e47027c04e808100fe020c09e8143018203a475d831b03f2305c4b8423f8142027c04e808100fe020c1a88b9d12da050c0a280b9022603a4460823f1d7609cc1b0897095ff075c4ca80a3013a1b5c57f84d1131211e4625c56919e130261a88143173a25b20ebc0a3013a302431481d718aa261462589890ad2169c23c84d10dd2300c4cc4c55925a028c050809311d6120c5ca85ad1dd61ebc2ba85730e9e1d443ad87ed0d3226640cf872d1c1231543d341d79322075c2f0869f20262682625c68f18ae1ba42358999189633d63a88eea98131a3c051809d01061aa435c90091309075e31489910fca020c03f86490d5a1974347809f013a024c04088eb0f8a075c4b6901919ea165c06080e91d76302407a814306a2019c80f84850906121c62589850886315c33c81f912e20ddc8028ad512f13026356865d014602842d687e918961d3c3a884431812266267ac65d1e4619e480881eb0cba1a3c3f280a1013a07cc0fc8971203e120c4c28c570dee266440d8b39070a33d280fc92d012623ac2d385ad0d323bac2ba8573057e1d6c58c882714f3067c63241d793221f9403f80830c9240642cb8f23022a1ab432e892d0126020403f88eb010619d433c829b03ae36f453c89a1179a329c66b87231c222c643ae805f156222e4547819f1d6a407666d901b8aae196253cc06300ca176453c83b31dad075e32e892d012623ac2b88b1518da31c43da85a7058203f407c81d71e9d4066040807f010626242b485a71896110c1e585850bc6405e2eb8dbca02b0b047a75013925a024c4758cd70fae2f347088b190e4a1c8c3ae8cbd156540464ba900f81d2165a806c23504dd402e33c87b1063540262688f4509a5401e03e887b045540166648483130a2ce437b8998a0071cdc231870d0a821102800c2f70f493ffe1e08a9e99f71ecc67d4ecb951a3b2a7fec28d0e253fde19381891fed3fee1d783b100e13fe619386870d12062428b8ff7855e01c27fac6a9132a3fce79a86869fe30b043148af10ad2067c2d3852d1711236641788d89fdf18a43f485a70a5a12227f6c28b0efe1c3a774c2b51dd13fae1d2818d054201c27b1ceeb0b4e16b43ad87af0ae615d47b14fe98a3206340384e158aee38527f3c30b0f692a863118c710b0a114c2288f1f0fda093c329819b05822a826d6c5cd0b86066c0b98dac9fcb1f8c1db8b329fc715ac3da4fe1878a2a7a5ddc72317753f7e4bc8017002a00644994fdd805600a433d4fc99f920c1c4134fdb8cde3cda7accf590bb123764b680170032005446e4fd985fa325a7ebc5530bea245a7eac18901d93a6619b8339044603fc4dc4aeb88523a62007c00f15d52b860078ae09e9b003c7a64f29801e3ca258fc00f163d3d4e0078f5289eb003c27a4f35801e3cd25b6c00f16d92c960078b2499bb003c66e4b79801e2de2719c00f1c6538d60078e349b0b003c6c24dd7801e375a279c00f09e536560078d94810f003c0434d67801e359a6bfc00f1afd207e007881e810b003c0424041801e0102044c00f0111010e0078042808b003c0224cd1801e33423a1c00f0e8533be0078cee908b003c4224cc7801e331a599c00f16652c6e0078b1a96f7003c5bd4b0f801e2c3a3a3c00f0e8d2aee0078aba95bf003c56f4abd801e2af2038c00f00e12ad60078ab4953f003c54f4ab7801e2ada7d0c51708e13df62d880ec9e4b16c409e4ee38a1213ba61dc17f02d12a96150871292570a7c147491f873a246e0ed822c922f18a4329490b88a6112c55249078eca1a9a481c48511ef136421c48ed8b5614ac2d448e58442399c34b468d81fa)) (q (ReplayFast.packedGroup 6 0x3dc547842d10be21f433c80ad05260e7224fc98117fe267403d849d11a225b4041808100fe30dc75d83631da2334c17f824b125a024c4ca849f12f20f646b68a99067236743118d4b151e319442f8879015a247a24fc98117fe267403d849d19a6020c040807f186e3aec17f88d112da0d8c334892d01420274049806311d60dc45c38bc30dca1b7c0f58219130a266418d844703a23c040618a92893b028404e862d16a635b43f4899512f21d5c5c386df133101ee468896d012623ac4be8ff11342335c799849d00f201ec3168b2f049e1fa42fd852d107e226466c83e2893b2ffc4ce8083010201fc61b8ebb11a225b41b18ff113423ccc66b824b125a024c47590050fb21c8c02f883f156222e443d8f9512f21f044ca8fdb205e2a3c0df862f0cb21fb42ab8eb1093e127433c869903e608aa817c75d0fd60af48264f9586c624b404982fd1ce63e52802cd0313413fc61d68980991f07ec18b4a798a9a1d5c3c548d191a22624041808100fe30dc75d86290ad22f9c58c87e9165629e4198819f05820bfc81c4a798ad218a4041808100fe30dc75d892d01262c643f487b50cba323c7f848d18106020403f8c371d762ffc4ce866901420274031902f0b6226143148a7906a20d5c1b0897912e2234480281d10cc208645e1826b132a086c5e248d18aea2342802cbff133a020c040807f186e3aec53c8361205e18a42d889851d9204544c0892d11d62ab441188310096066480289a1209e2c62468cb9511a1413e49680930d922efa802c09311d63ccc7704a798106020403f8c371d7640bc31485b1130a3b2453c904f20a240144bc4a798c5224b404988eb0f660c0c1808b190fd22cac2d48827058229e2802c083010201fc61b8ebb20ae40146d08970a0af020c040807f1a2a3aea802cbff133a028404e8bc304ea09ac4ca821b200941468278083010201fc61b8ebb17fe2674050809f013a0bf47ce81eb03f225c4135821b067603d481f813aa09f2ffc4ce8083010201fc61b8ebb13020e141b989711f3e25e2817cbff205d408661b8bff133a260433480630d521b1c4b8838520a22f4261bc98117b22684496809311d630dc2fd85fd204225e41d3897d0f8226547088b191e6637c2619cbff133a2604050809d0d521b1c3568c32a0432604810874f15323082810c981186e17848108bd9169a2682810c70d0e1e413c6b68c20986f2f6461b4fad97b62682652c62915892ffe3dc8bff130a3eb44c489950c52120c65285b312da1eec66c897882330bf408c4ca597fe19a44c08fad13121f94041807f0c9219745f4808100ca1eec4bc859508e210f42eb8dbd0ae23f643da8975060a308262bc01d01d92ffe7d689890f72265465289990ea21eec4bc89950b5e2ffc62b4fad9f5a40825e5c3ad17953eb682b8981010201fc0418ca71332205482c835106fa0dd41c383891d7625e44b8896d05fa3eb282cc0a1013e2fcc21250579302028c050874f0ea2266440a87a90f561c5c3798b8b130941562fb87d6a09f020403f80830c3a188c6de904f0bb1414e28284ff0cb541468248218a09f13b4822504d8cba1a5a825c71d173d4126050809d04ea078c139504784ea09cc0f18218a08b01fc030904500360a340b450458102018c4608167051d410e3ac878ea0831c5c568503f81820c640748974a07b15c43198b94a07717cc2f88ab09a9b11946a65039925a024c5a350378f021c3a81ac01b02d140ce3f69031833e16a2817c121133940b630087da889b17fc2268584a0571eec0eb40f1828a050c05c80f084cf1a1434582670e0540a62e187d709aa1c5c38650278e5a2642812c0c10275408e3df89a499130f4c64450218f7226523c2c7590f09407e07e863d0b514066050809d0d521acc3668c329cc314bc73050178eba1faa5bac44316e92ca638c8b289cff17b473f501398062692808c5230a5e1e2a791c4ed0bad37563ac8a8e991f15a42d385a9125a024c475865d086a1fa43f687590eae067c5478e57191e03e46ea4eff98ba26025c6c6c515d12d761b18b8d01a22d7277ec0bd0bb1306660c89a49df7036c09d4ed98e2e2fb43f148478c0e211a769cbdf13110996132831e9a27166c05d85d8988303742de4c2b916e155a5b9c61d0c3e405a594c5ed0fad229e0b385dc83df028c0508c2a83af027c04e807f047d04860eb81211dfd04f61808ed28243075c4ca88a716e61b4c4cc86d912e2048407a81ef130a24b404f809d012623ac07f8103020225b40a1813d018231043148ec91652344c5494c4186b63102689c3df0eb21fba620c08100fe020c183898106f63b4c75d4b73824203d404f809d010201fc04189910c521fb468987b316e60cb407f896d1302050c09e837b070a03046208eba96e72dcc4bc4d1383ae26544c8862903de261409087ed0fd20b040cf892d01263ee45478efd191f24b44758bc982020cc477d4b7383ae23463e08994914f07bc4c281d7132a048404188a7132223443148bc913121fa43a78c8f16e61242647c0f5013e027404080650d4e1f042ca897908e203fc00f896d130209041c28142979303d404f809d0ad2114479148a783de075c4ca8121114e268464786290fd21d3c5a680831a261a14343846509221a9c0f187c11182165c4bc80dd1791344e0328ed90d09323e45389a103de) (ReplayFast.packedGroup 6 0x15541de89a10fb21c7c390862918152ece2f0891695ff0c3c57f89a1186e2fbc5df8bb313312efe4d0807b1322028c05088130f5a1bac7548bbe9767268461b89a517de02040318c4d0e9e1d443878995075a25f41478bb31d5131364d08c37179a269261bc69f0886211c5f78b04908f17844238ed295ff267405180a10fb21c5c57f8c37133230a64068c28986f1a7c2218c2f8aaa1b2c62c84a0984f030c18d4aff933a1f64496809311d6269466b8aff1332155438f87210d963e646058b9f0c5e3234774904295ff26744d28aff1a7226943ec871700f6264405180a10f4e1b4c613899495ff01ec4c886b916aa265234fc69f11a701ec4c88bef0d091a7e03d89910d521a7c4ce86e70daa26644ca8c9d090618a467a469f893201ec4c887c511a61b643698999185e19fc3de89a5024216dc2de8aff0d3e253c619c69d0e1d30be03d8c2f1321234e03d899111a630be3458bef80f62fbc4c848d38d522654469807b13221f1424c8703042207ac61389a517e2020c040807f1f3a3aea469c99509061aa403d89910f061bac60a8971185e25e41ad8c270d1607ac111892d11d61a6434d87af0f6219947308e670ec23d444694c2f932a1aa48118c2780f6264460cc62918a9305e00d80ec982b01ec8134bef8e2e1f645f74c0b9f3224b404988eb19ae19643f48ab11d6a37525ffc01d02d12fb64a7870e97cb03d45784b8780f62644050809d0db22e1a5ecc0d106aa0c625e8c35706312f0e0748bc186fe0c9a5dbc61f0b852ece03d89910db2028404e820520192e9e7a8883a974711e403d8991125a028c04e809311d633ec241898508d6132c2d8896d158a03fc315833b067a1ec41838309202a1a5a468c07b13221efc4d2862918aa2f344c2875108d6397c4cc480b994e265208fc8151bc901ee468807a81ef079410b407b80f6269407b8bed200a03dc03d811f13491d8e2d885968d3f03a42cd41ef851a1c3a08fcc2f133103de4ce80f70d521afc3b140f781ee26840f787d881ef267407b89850106020403f8bd91d76047c4b886690d3e1f8c38b880a823f047c4b68c1700f62694041808100fe2f6475d8ba717462ecc03d902297670304041808100fe3aec4bc82fd06312e8e041808100fe19a434f811f12da027c04e8ceb028a03d42d8898917ce23cc30e8dbd17463bf40894ba380f630625cec37f0b6203a413e40f7933a19a434f87e30e2e03dc4b88c5b101701ec4d28ba703f23ce207bc07b134a19a434f899d10161f8c38b8499023e25b4050809d010201fc0418ba313122e7475d8ba701ee265437d865d15ce19d40f5844304ea0ddc4bc82fd207e166a5cecba3131201ec4d286690d3e1f8c38b811f12da0dfc5db81eb173a19da5d1c07b134a19a434f87e30e2e2e645cec65d18991d8e3b1899883df01ec4d2871903de266248fc7191821047e48f89a100f626944c0811f133220340f787d8972732345b9c4871e85247e08f8999101701ec60a89a48ec701ec61389a4823f26043b189a11846247c03d89a51016267407b89950cba1d8c4d087190d5619d422185e10bee26242cd80c1023e0d745f8491f81ee265432e876313421c643558675088601ec4d288d1133a26045c98c230bc217dc4c4859b0182047e3df897901fe047c3268651158a16b43c5869319f51d8e3b1899d11a301ec64e476380f6269477f8bd900f62694334869f1db2020c040807f1d761d8c07b89950d56197433a8443130219a434f83ad12fa0bfc48947638ec61d3c03d89a50cd21a7c76c80f7132a1aac32e869508f226243e28115014602745cc867511a226123b1cc5b131203dc4ca865d125a024c47580d100ce1d8c4c28b9908a2302c38d871d17651d8e07b89950ec61f14355865d022a028c04e891f0cea234622188d0923f1f1433481150146027438b870d079623462dd84ca8ec7262407b86690d3e15a423c808100fe020c24b85a7087e2dca24fcd2d0b09127617e833a873b41142ec41d38cc2074c33b412391b21d8a07bcbe500f7020403f808317fe267461b8ebb00f61aa43568c33204226544bc896d173a0bf418b807b204225b4619897917fe267436389710d52028404e81eb17a209bc10d80ff174501ee041808100fe30dc75d8bff133a23444b6836300f625c40fc80f7073a2654041808100fe30dc75d807b12e207e45ff899d125a024c47581231342335c7998f8b1e6220ec24e87b106063dec4138719088e26645e08984893b23ac0498bff133a020c040807f186e3aec468896d06c6048c4d08f3319ae01ec4b88f8b10763cc40fc892d06361ed40618fb68247020c040807f186e3aec3f2807b02463fc44be439d8106020403f8c371d761f9403d812312fa26041ce83ad13410e761ce8083010201fc61b8ebb00f625c460881f91d5a140c32e88d112da24b404988eb19ae3ccc6538f310f6a2e7c02f8303155a22e421484470d2a1d6c6ed8557037e18bc32c439d8106020403f8c371d7601ec4b881f917fe2674468896d06c603de3d9831680f72604496809311d601ec669849d093e03dc4bc839d13423a248178c8c873b0dc4050809f0c521fb43f483d30ea21094409899881ef2ffc4ce807b0106020403f8c371d760bfc24f865d0f6a260424e88d112da0d8c7688cd3125a024c1ec8d6d15320ce46ce86231a96))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8e50b8a13138e247c50a4b8f942607e44e34b879ab227125c1c1b308112d562ef85d7030205a25a5c06b0c352bfe50b871914252aa605e8168954f018400a8f28934319744d049a58cba327a4d0c6950d621aac4ea499d8ada07cc55449999322177c2eb8181132b144430d49918a62141c2b149898796177c2eb81810a2a186a4c2c061002e006400a89309303125c4bec4cf09a2143c23a4979858e09ca4b8c1eb165925b60288274928f0144139492d85a601fe030807e92571ac46a1449b8f5e126a485c30f11d500c6125803080eb0c3c03a461780c205f403846138c2601b430b466789f2199a475c24b1161234e014890a91a31aec5fd48c1807a3d3a03ac7e500e9211e01d8e089017136c8014437812e313a1f9c9191c190e7621b8dc0871f150c6be42d18da2362a0f6c6b1128d077e1b883f283af1edc7a4414d852a077a090c2cb1695028e0f2892a8143133c29984d2813f018400b80150032236a04ec0611969020e06e80be81030184168407f802e38ca03dca4b15e229da032c2150d150186030899d0106020403f81d71d76019403d896d06aa2f3a03dc06506a20e744c28061133a16d481540658106020403f81d71d7601ec4c8839d130a01844ce8c8713121bb44c0809d06ea0e244bc896d05fa01944d087d90e2e1a1c0f58c0080cb01844ce898100ca0eb44be87b703ae22c204ec061133a260404e89a110222f2a04ec07b13220e74468898480cb01844ce87bb00c226744c0838700c9024e2fb8b9080cb1ee40324061873a261403d899100c225c4378809313122fbc04f409380f626441ce898500c225c437889810106020403f81d71d76028404e8bdb1342024c4cc80a306a20d5c62e827312f2269411d880a8147260403d8991073a261403089710de2028c09081eb15fd0486041808100fe075c75d8f9b12f1028e5ed89a100fe0204041807b13220e744c286f1012626640eb8ebb014202745c38371203226545c7827504e626940f5821b0ea23cdc34b406580f626441ce89850de2028404e808104e64124124406180c20194423409f873a261403d8b491321019603089811fe225f4125809f17de01ec4c8868500ca2c1204fc1d70f8a0532049c0a30142305440987ac80c3020c040824b073a261403d89910dd21b5c03089a50f0201ec4c8839d130a075c09084bd17de2d0a030c06100f626441ce89850106020403f81d71d760d8436b899504961f144c0892d013e027404988eb0f7e25e41c7822305fa0cec19b80f5033e23044d083ad12fa2e0c1ea8f9d063207b406080a71e4a26240698e4f0ad23d3c31385a6918301ec4c8839d130a1ba44cc8083010201fc0eb8ebb06c21b5c4ca87bf12f20bf4111833b066e067c354892d012623ac3ec872111821c7c44b8edd17f6335c5d348c18106020403f81d71d760bfc1ce898500f626443ed8bdb063217844c480c100c711ac2cd4061930223045f88981118201ec4c8839d130a1ba44cc8083010201fc0eb8ebb06c21b5c4ca86a9125a028404f809d0126018c03088eb04460bf419d833701ea0f4c0cf842510120c6418b89a1079e030405381f503da1f641c9813b0e3e225c4b68bfb174a198c55348c180f626441ce89850dd226640eb86d7132a092c3e289a5029a1d444be8bf30142027c697842483af260403d89911182082c0eb8b54918330641ce898500f62644460845f11a6075e03d8991073a261436b89950dd226645d1899d03ae302c4b8835b12f22efc3df901298332e8c4ce81d7181625c41b2896d06b625e41a8809f013a042477d4c0b83ae0d441ce898500f62644050809d04221bc413a4bbf974626740eb839d130a01ec4c88629134a31744d087d90e2e302c3788bbe98172e8c4ce81d700f6264479d8bbf92e20d6c5f84ba380f626441ce898513020ef44d088d18dda2efa0ebc98100f626441ce89850102018c468874f17de1c3c0eb846b0d16082c1d3828e83af23443a78981181601ec4c8839d130a1ba44cc8c190dae26545f7870f0eaa1d4c3788971125a024c47589890ad22e8c4bc822303ae0dec4b68ac501fe18ac2d5833b18ca12143488fc883af01ec4c8839d130a020403183a7051e082c34f868b097a075a468c98118161aa403d8991073a261460c86d7132a1bc44b8892d012623ac76e88d113122e8c4bc822317f61a6c3d88f51090e0cec19b819f18ca0f546104ba386d62e3c7d648d198161aa403d8991073a261436b89950de225c45d188d112f12e8e1118ba30d35306603d8991073a261436b86e919522652605c981077a211e5df89a080cb01ec4c8839d130a11ac221806100ca211c30d4be987b236725dfc7d90e2e0e744c2807b13221a145df846b13112efe03d899112eb1f642fb871718122f7a34fc01b0416331a1cec98117de25d403d8991014602841ce86e7102a1eb21cec69f12ea2efc6058065093211bc041808118321e045f4807b1322020c387894b184a0e7260cc7b912e9302e5f7869f177e25d404080831816205460c4c0b977e25d434f80810106302c60ccc7b1519302e03d8991014602846394bbf8f6e25d25aac07b13222bfe5f7868692eb1a7c221899d12ea2bfc617899895ff2bfc4d087d90e2e25d405180a118512bfe61b8975934a267403d899112ea26645aa89950d7230624bacaff12ea) (q (ReplayFast.packedGroup 6 0x433e86790d508ca42ac8578c5521c60e3c1e990e721d3005486850e7a15e1ffc871cc550bb233f461d50d5a19e3154855844321c606dc1c7801921a611a487389850fc62c3c86a50e7836e439600a80191f9e24ea871d0cf18aa42ac2218f2321a611a48548cfd21c62c3c49b4cfd99fa0052871c93b1f9e24c2869d0c921a611ba83ecf23127615a4221907ca1ab1fe420550cf98aa42ac86a90af21c2433c00a8f590a8642d486f8ecaa19f187485590d5215e438c1e990e508ba433a872cedb0bba05a40358d2ca1c742ac86a90af0ffe4382765cecb0e1943862eb85d91db642d486fc4bd0b2d437650e89f321b70bfc18c50d994ea42cc53350d793fe0d744db50d58796428c8528d49071e175a6a4c3cb1a921772869c06f1a59434658b88eea19f1fb447750cd802a14ec4534131826209aa865ca1914ea00c44eb50c98a1210f42374025804a23c2863d091158a26b2581cb03120143160478408971f2e3c4ef50c394120d5c4f950c186d6256a248c43b092142fe85e87a90fa2206285ec4bb0a1e158285dc015004142e653e8a2a9a93006400a8d4908e942de40987a8a16b02ec84c50b3994e29b2858c06d00de0f32857c1b721510a1e14381e8a15b10042018016a1573dd462a8017036e315400b90a9835e1762853c9db14ea27cc1b089db14d62b1c50450a585aa1c32851c1b7035e176a850c8b11435427e458909d943a285484dcca7142d42660be81689def14ec77b4bc594d62f1451f509785fe0e6284ac1e90f7e091a7bac4eb1ee9424e2b48a46a12315a450744198bee290a20bc419082e1ea2606c9f313b63034531508f85f220643d4508d83d20d243e1508b8c5229da844c9db14c629ac48f89f2a10f18a45385085947e2934841cbf514d542065328483147141fe7e78a4ca0fb17dc2c2507b8fc641e61d6881aa0ef0bf456350758fae17dc51050738a1e11ba838ca95066d41be03884e51afd41b638787311bc941ae0d680bd022541a653485ed14a1419e036806f079d4196356904ca0c70f541eb8a8ea04f005c813506185ee1b7c139499d95d22afc2c5899d0b09417e1df8aba9c93181c724505d8f521e8c161829d0dd60be282dc45b099a141c2204bef84062fba82cc30d0f692dd63c5814f96ea12820a5c14b029d415e1e584cc9c8f201c7f8472b80be233c395440799ae314c7234405880a101c04e5051960a413e1e08b1ea0930dcc1a7504580aa09aa821c237069d40fe175826aa077042c1a7503989da1c32815c2c70f51409e00a801911dd21ce439883aa04713b469650218d9a274a80cc831009d405628c8070a02709cc13882a505f540361058326a00b084c79a868aa00717642eb815f1fff13940384ffb935e0d744fb4ff19fe23fe63f18ff78c1e3bf25d2c5e317493fd610286889fe71f8c7f8c7451df93c4640884f48c7318e478886378eae18dc3f44f1198a63c443ed46399e02314c3f68b2f0c722a3c81d87da85130a2400b4feb901213d27f4c3ab075201c27f2c3b7076a01c27f0c7e3076e2c7a7edcfb71f930ed46684fb7900e3ca27d6c28d03d12e263f58b2f17113e563b4876b00293d4e06e87629e9f3d3c4e886bb14b53d3e35686c713a53d3653086c713b101860308ffe9e9301847f44f3980c23faa79ac0611fed3ca60308fe49dff01847fc400f80c2003a570c06115c13bf60308f4c963f018458f4efb80c23d4a27ac06109e93b660308f3496db01845b64b2580c22c9266ec06119b9337e0308cde96f301845bc4e3580c238d26c2c0611b09375e0308dd689e701842794d9580c236526bfc0611afd005e0308016802b018400a401980c20062668c06119a11d0e030874299df0184677484580c22112599c06116652c6e0308b1a96f701845bd4b0f80c22c3a3a3c0610e8d2aee0308aba95c701845714adf80c22b7a029c06100a50156030805480e301840384ab580c22ad254fc061153d2ade0308ab69da715b42b78a949d53295c58a8a769d4b018403f80150032005c02286a69d47197435686749d130184304860500e1376e0748dda9cbf0aac10c4e3380c200647514cb180c218fc3208cb09c1b01841088ff29c1331743d8833a9bcb01847fd4ddb80c20c9c5708dd5855637060c683cc9b1718a42b485f7179a335c32a8b91049e1fb475a82c1086d35f60308a9f0e1d358e03083b7076a0e7c0388abb09ca176a6acc06100323a926a1c2111fe9152e0c08aa8890312042a584a49a5f18142ee4d2d8e261c34167828e99eb018400b801500322312663c7fd0e1932d6166828e99571ef45134ca980c2182c7a64c9f80c23f843f14c9d80c220445bc4c878f6e27b44f987b918f7329c4f54c7380c211ac74386850d12258c28c82ad00e1317611186bd0d31008e1c388150045032655888230192052405b4aa198e2178c2b5875115412aa60d68aa898b70e8c3894c598cba2e6262ac2d5059a1c3a627c6c519553136142870e928f1bdc4a34c378a0e144c386455186ba2772227c551089e12822e5c0510b7506762e585c3033a358a617c0e1017d30a618287b4984b06cc05f4c219c0e1eaa1c5c38b04f930662988ec2982b041c0424c0b9162277a5f8c29d05f12fbe11a82708a531fb43f485c3058214a45c44bcf88762df25e5c4830d5e2d025dfc9df060a27725d2c61f0ca5) (ReplayFast.packedGroup 6 0xa3c2cb808f05da42fa847c2bb09ca022c89585d9036a02fc888908ea25705640b1911100e144a61e5870ca2433b2c88e86dd097a446c23385972242449e3a78bcd145d44862219121222f22c488b51258ed60272891c071051e0384043512181d6038c0388e45126d447e2eb910b0bb9447676d87010eca1c3288dc475079601b403785d7223317746b7801b1a593b2e765876716fa376474451159b462352765c76705aa2a7476584bb222a20344018f1b0f521904177870f002e0a3a88bca13138e2e3c7568a14a22b3b2c37b84bb097a1d9c386870f09ca0f2c2cb91130fea2fc63d482c317e1444e2ec90e10c2e02ec888ce4501093b2e3b38ecaa21f2e5450a4cb394d22e5451e4bbf99662efa886c3d913f5442e0d890b4a2131f04380836d1f9609741a74fb394360f64503495f828a257c7d98140a1ff3b6c2388f0d8a2a175a74fc1f913e10e7e3038b7c86930bbc3d44347802a05a216ac2d5068e0d2416a839f0a2a441c78686810daa3a7c74487b721a13c361cf85150692441c16a8f0d08ea11c474484bb0dc2434420083f1080643fa883c6e70de611c21a4c2d506920d1e21e871318aa2a341d185df036e0d1a882c9ff06ae27a2880c2850e2540ae5ef8a4c86930b541cf851506923a24880902b2206441436c90d0a20b0e7c1a491010a2a40ac88182d508e21b948688e889887298c5388c4314ed440e37586f708e140ae815839f06923a2416a910308d630cc3815103873e0b541a48e8920561bf4619c285186540ae1cf83491d120b541d4902aa14f28244f982fd214d40ae1cf83490c0e0b5488286d322023a2440c9103011e42f48155105873e440416a851508e21b7488283eb0f8544161cf851508e21b7425d910106923a2430382d5103240ac881c7c307fe0a1438984eb013944061cf834905aa145420083f10806440423591030db21bac2b3849321fd440e1a4910108d6440c3de8702a2070e7c1a482d521ea3a22880c39f05aa0fc420184010a2a3c3423884bb21ff02740e5c63f0efa072a87ac2851ac71d9c3874349873e0b545be8b810dae1ba41a48d62a1a33154142870f0e2642a627587809ac7200462a83431ac61f0a7d5c3a30bbd358e1f58d631a15200628a8de486df0ed455d4349873e0b5428a84431002358c20183f10802178430d815f0bbe13ac8568015127615a41b742d5873e31541a482d4881722c41a5c9f5138e277c50a8fab13590d2600f8c89071e06dc00c43438b9e1c342a1878085ab43d416a8681073e17841e990d108d6164c2c686071d120d0c87f87db21810d0e62a834322021bac854840b06e20bc41a5834904d60154209813ea2030f4c45890ff963228721a1c343064d434628a844317021bc42f090d10ff143d61cf90f51003173c400870ca1eb0e7c6448c550bc243d430390eb07f6331c27590fd8fb6261287dc7671bb143d616a839f18aa14542f090f507f6101430d81810bbe13ac00b90f9802a261487bcbdb127543d622190f197be2882872c35b158d43460c68ca90c35322600e84ed19112dee4088b7aa19f22c450e50a58ad2292a846c08721c933de5078a4d00ea27925c1c0ff13591fe64588a0f2122161223bc1e9010d10164048b7a86df1614510434186de0c9a16ac39f05aa06dc2e790a506822a341a3c54300310d061cf82d50b9e42940db84771d1233dc2c985d10a2a11c426084bb080a1fe4324840d0816359c3c985430e2202fc051829d06820d1c570826b213d1fe6400881e880b06dc67b8405071e1922202c1b70ff2200431f8f1b080a102223bcb7d003e0e3c00c42d5873e14547868477097643442c986071d1211745c1908d05a9430650390af96de29da855c67914c10b5616a90a9811a022c85790a91c890b562f090ab05aa33dc860801509d62a92860c8d521da24c267bc28319ee005a855c5e118aa43c2846ce890c0e1bcc36e86f70f86433c3b58769211a0fd467a8017218222c2846d0ab215e0a0c846820721e722c450550cf9c8a42bc85584151e3542be0d990ae97070e7c23b90d108ba3a2430385930976145478685e1219e2e0c1fd83f921df43c43be801721dd43c60e58e4521df261400a88d521db308c0104b838f7e3a243fe8b82a1d71f6c5164b839c8a331c62a85d308122e0c62d50e78cba310a868c3cb16fa007464450cf873e11dc25d85151e1a1d9c54684750b263a240e58e45219e203478d50cf880a31542048b83215f06bc62dc0bf010911de28a84771db611c430485df003a316a855c40b103240ae16a902a991332242ef50a385ea42da644c18118b706bc0b4439f87a642ac8678c5b18aa322423290af21460e7c866808921d10e7e1cf85d8a1531a743c050a38ffe400c14287fd0e1d322662d8c55219e42ac1e990e7191206dc86690a308be4342851cc89036e315487390ab07a643243868543003243a2644d0e718b6315486790ab07a63c8c56685d72152022447790c90dae1ba404f8b0d0041316e87390a3215e433c6448c55219a42ac1e98c5b08ba434262dcedb18b61772873d0af219e322462a83f10c7e027286ad08914e1322686790ab1e462b34801828521aa1c3c64488eea1ab42ac8678acd1e460fc449b50a3a19e42ac1e983cb2146229c2eb90d50e1a20042a1801921a1438e37986e10f01435616a8a8d010d))) (q (q (ReplayFast.packedGroup 6 0x33dc5ed90a0a06f40dc1b88015046e077c1758109208945765708fcb0a12447a61ac5d9017e187461a503788ee0a24150915e88ef1c3c49684770f013d563e083c9216204c405e86811eaa11bc3818fcb223e062407184eb079a0a8488c90369eab110c235915c826304c43f187f51ea9458e1cd9155872e41f60cd81529eab04c43f185d90bae05fc284807105421fcc6be4ea7958a26e261dc78f05321e2a393c39b1d4e0e6212fc15900e104c616a81310c8202f461d87bd01161a0433484430d523d542ec850902b206940b1912b00e202143a7870b05221efc3f981e9212a086c131825f0de2109423783c9064e03a483e8727229329bc5348c7d147941f651d8d5b14cd1c9e7fd80250e4e283450a8d5b89061a6a393cf2119ae1f643ed850500be2ac44678727185a00dc6ce8a27143e0f547578eec987719047aa85d90a121d9c89544c1802a0574099d12900e104c605e84c108d611b434082d5153a41f43de8c310e0604cc61d80150efe44a48aa82eb0e1e01c42cb8d5b02ba04c261dc6a9017a1304235907d0f7a2a742218c3b0bb21fec85f88e78042238c63e88da82672a7440e9149002a1dfc89491550e1e200c090859711ce1754098c5bd026604c405f5149a2920272580cb0111f130b64fc8555185941f62608a9d217a02f43408767217e1c3c83e85d90fea1ea482e82f505de0a3a83ec7670e1e42fc8b091631b09388e4fc8b95140130b64fc8e231401130605e84430f7a2a7488984bd09821bc423487bf186241f43fd85d5217e423400a912900e245745708bbf031202fc6bc81c9047e0d44616516597ce292a616c61d01ea2f9c52289fb185a273283eca9d222611a42ec907d0fe642fc387916100e2458e8948346a2c301ac0ae915f810e0a3a8aeca2d1f9e288283eca9d05aa200c3bf8015002e41f44c24c319862175a889d0c921a60b3c00b508d8c7e42344984ecb90e607f275ec58902f21612382c305140902f6382839f017a3b2c15d84e5161e1f8c40d8705073e3b2c15d83cb1db612f475e87e309ca19043f99112a2b70404460511b949a28247ad89c0a18f431c4fa4ecb8e0a0e7c05e8ecb0df6446c23387e321c22c3c3fa881a817302e4020511b873e446a765c705073e1e4c76590e10f7a19224adc36d20850e461c8895aa2b305a414485430bb5455e1a787c2a2ab0b3c27290bf0e1e09fc89142cf8e1a0b3c38951098f8224ca877c35706c626aa873ca1318872a644ff4705817a0b543548705221243bc8739155011a022c0da878118863764045828f0e1d310e2218e450e1e04843e1802f068a310a8aac0bd0e0a442487790e71ad633b43245153a2961d4450191519ada285a8a5ca151ada2802762c0152295310e5318ec51885452e04f80171fa6409a88cc27f22a2021a87ec711011e0a3a873c705221202f422186a921ce02f438291090df643bc25684bb03964464320914b0bc23a242e790fd229f1dfc6cd514b817a1c1488486fb097a12b425d81cb21de190488c84670886165c8a5914f00e1454611881e8a29f110c894914097a327fc5e889e8a29b280c5e889eca28300548a0514b81c245048a4c77f228f42fc04351458bc244c28a1ce45010d45064c2809f002e2354010913f8e323a8a88ccb7d08ea0f2c036806f223143be05e8705221243bc37d898908ce12f489985e10fb644f65378a692277329c53b5139840207a289bcf2502820e140e6513581161e0489551338bae13ac2cb90e1222644760458780a1df02f438291090df6262423384bb095a110c354911d0bc23a2487387bf225243bc0c78dd90e9e44c43ed8a61124a267c5348a0713e2197433c906503d607cc10d82290d2a23040528085050607a2898cae121d544a63bf827f0e1d439e52f8a7314ce439c536511d8bb2175c3829109017a1bec25e898908ce0b54354859721c2444c30b80bb034a1d3c385808504021fcc0f4821b04c6097c212911d14be4134533511da23a29848328a68a23b1f6451290650e322992884c6e50f263b2c76d847121fe1c34697806d0ef606c41a34705817a1bf476587051d121bf434e8dd88e0b02f438286fd097a3b2c23384430d5244243de911d0b2e038c075869d1ace3914038511da14222c45098b8f15fe19ea884c0bd0e0a1bf425e8ecb08ce165c34e91129d971e4c5be8475079601bc38982bb051234b2665cca714050d165138ca7145102f616a8345073e2f4c76591030dee01b4284847321fe177488f8b1b0c3a35bc05e8ccb2212445e6ba8a2e9d9744741a2839f17a62dac3a387952252119c6a4cefd21e50d162218ecb068a352428a911708e1448614f870e9a930d1476584431a920aec2728edb222f440c36e8ae1222d35266a491030dee01b40378509223243fa888c39b1439352676591110e9e1dac3b490271a922c748705111a23a12f41a28ecb2252119c3878597223e13ac85f912304fe33d457088b0a17f0a2438743459d96110c85f851516fa164c7448471220612ec36e91210116444489885d30e16445c1a28085017e256c086810707210d1610381e9064e0d141235131a25a02140b185df225f06d405f512d85061c4a888c8192221448640c91110ed63e543b48017126d44466a987a8a17f3b2c89091030dee01b4037850908e643fc2ee911f057635bc00d8f950e22) (ReplayFast.packedGroup 6 0x359c86485090baa0e947f482850f963cfc0c48b24850f1e0487186d51db50a0614380bd05aa0a0434084bb0886359c2848fe51b06239c23b918e89770b5405e82811b06187425d91030a12229c2ee83a10e221d3c3b387e911dd12ee16a80bd0502360c340828710021c0425d8c329b073ff42ea8c4498b73e744994c338886359c2848fe518b611dc6194c5b9ace17541d2828505161c2c03883ab031230cc84790cc8f2746248378c07204d1a061408287017a0b5422186a90d021bac3788d670a12359c2ea8c450f26239e6b385d5188a18741d28285051601c40c488e7225e4332473c8db0042300c477479388ee239a340c281017a0b5434087931ace142462d4d67a26617723c9cf75017a1d9c38790bd050a41bc3fa83ab22b11a063408281050e02f416a84430e0611ac2348fe51eea1e4c8be8c5b8baa31147ba83a5050a01c40c48d67225e19223c9c64108ee316c84644778c82059c55c90cc85030a1c05e84430bae176480187930a1213ac1408d8322060a140b28acd055611dc0b28fed228238ca6c1c281100202f480185d902ca175c275828705aa110c56682ab1866316e6ca8d83002d30ce46f88d511b62f8c4644281817a175c27585d902ca400c142870f125a1a0456683a9050224da410c23105ad0d263ba880d06911e4e05e83b520050a1e05e82d5050e1a746ca4287817a004c3de879305aa0a1c30e88210a1217541d282a100e20eac0c4809d036a316a410c8a710410a1e05e8c33200508f6143823d002d0a0614081e89d3f3a7c4ec47f98ff2291a400c0bd1002462a410c8ef10421fa28c8c0ff19b5463e4978087011202148a0518da05e2aca143c287002d462e05e8dcd074e229c7fe8936a3131d9c83751879ffa02248bec70d059e1e02899c3a10e2537362848de49adf1f1c3f144739426271c5f18a14817b02f43dc80bd0696373423986f3220e3b6c036806f0a2a175c2ee82bb1ade192400d808f0ed244ca6b4c08f1ad143f6182917c88e70d2c6e684731db611c4036806f0a2a175c2ee82bb1ad635bc324801b21f944ce14787109d8b447c2cb46e1810e02240428ec488e702f437c8dcd213e02f423986e10b2640de74482ab206d1b862398467097a165c075807101c60d2c6e691331ace35ac7224473817a0d2c23986e10de62df46e683cb22cd445e6b5870c869702f41a591170f8e39221a5c0bd0dda1bbc36a86e70d02373435491170696164c81b917b8f7645ea8c1ca6914de3894503517ba19e22c450689c7142a285c4fa848304461d4434d50378f9a0c9a1a5d11708da02f437686ef0daa1b9c6e6917b06961eec8c187bb206e165a8c2c9c317f6277281bcf75206e176402b8649035606d4205838902850d2e8bd911708da02f437686ef0daa1b9c6e687bb0696460e2d9840a86973dd42cb90370bb21eec02b87cd13c219240d581b502860d2c03a8a2ea2f7445c2368ae122f545f61ac8acaa2f702f436a86e71b9a459c05e8dcd0dce1b5488b846d09d61f2c2cb80eb206e0f342ec82a11ad61c3a88bc0bd0dda1b543738dcd1702445a6e6c7b701792e8e5d189de992704c452247f98bee29ba098c5f714d102f605e81311926181c5c086f10dd2373430385e108861fe428a800f15c2206a6e6c0bd0262324c2218dcca2ef1d546464dcd880a181c6e64c93a2f602f48bb86d302621b5c36c85150bc245e457088b1219e28346498a16a2f71ef48bbd1770262145405e917b0dd617848758ae122f946063ed8a1aa2ff2a64502517d8fb642828bbc2d5026245dc74485e122f643ac3b3880d1e36200c29a90bca2f704c405e917708d6110c35485e10fb645228bcc5e121d545de28a90f1831a186a6e6c5e121e13526042809c8263352405e86d3026237343f1881b161e142434e870ca2e333845054d49817a04c46e691711a921bac88b846d22eb1f8c587881a9a931f8c8b887030e8e35942848d48a2e7211c34c51718de211a477e8b0f21e545be505807513c145b603f8aa7069d45ae50b807513d945a650d85f7141d45760da915ca2bf18a453a515d835a176a869c56914993d568a987e89b9b373405e81311eaa1b4c3e14f9583d202126e6c0bd21a63dd423681311eaa1bac3408dcd217a44945708f950e1e42fc8ae86490bb14496892881922b13e563b58f9519ea3564485c90b1d7545768b08d8504fe0d1a6e6c329017a434c7ba846d02623d5436986eb0dd21aa40c790bd22ba2b844588901128225ec50689c7142a287431484830fd23d8c3ae875b1b9a04128aec819224e456682e870e9ab729ac6ad8a3ea1a702f47aa86e92192434c38687130ed20aec1444def860a0d6c6f75135851211da889c041008600ba833c7e91cab39545145037a26a42d27aac131017a110c3548f5520ce40dc36b86d90f26444c2368ae1116242848658901128225ec50689c713be287450b89f50aaa3e743ec81f50fb6335c71e8cd50f0a141474b5113a1920aec8895117a19211bc869870d0e260b3c036801b22b202343c050b18d221fa2833c1311eaa42c481b869d0e1e0a84038817f0bb2187488b504585be1e3a81bcf5502621f0a7aac7c11eaa04c405e868105aa4114381837122ba419c8af903709d6459e3868d6b0bad457e046808b226a1e042ec870f036a0a84090834ea08b11ac378846915c2)) (q (ReplayFast.packedGroup 6 0x1a2c39b8e371cdf2b8472a4e3795c2338246fd0e90eda237c37888b10de245ac6538a14989328544e389f50ea2088c3f4833b0b4a1a6a46fd0e90eda1c0c81590070652092c3548c4911be25944cf8a69147a29bc3a88e11235931263f58e3705fe396246fd1a121d21db4381902b200e0ca435483d318921fa48338e5906e20bfc3ec87db20821c5c2f08363233e1a2c0f5820504ba0c7446f834f0182042407a859b17ce26ca624c3d3049618743f38c49237a1f643ed90410e2e17841a8868b0bae17640f58205041e139473788dea37b25cc49c89eb237a278a8ddc1810bbd41063ec904115dd401e12586a9141a285c50a875112f6250419487eb0fd2068c2418b690c761a6c33282bd200d31267918c49233d40ae3b6870321d2468481591baa37b18ec8d6502b977e38dc1e98fb31ae60f645018a010ea21f643ed87e90e2e178430e919f0d16175c2ec81eb040a083c272902b1cdf05740384e378fd639bc71b51bba1d21db435491b9941a285450b89f50ea21fac634c48318d2343a8dbc6170b351f7e8688e890fbd46d64f1835713f146ce4f2835713f51db687491a10dd21cb43b68a6b147e46cc3458213041634b427284ed00e223bc853815d01be293405f80f5232946ce50e86eb0e5a46844f982ff0d1629d44ed89f306c23452892c3bb14551db68d0876d0e5a1a2c87486e90f86084c396820b1a5a139403884ed224a1fac3f6874f0c3a1c3c8b091b1831a1762892c3d30e5a34b42728071220213b48d780df02ba158405f810d077644928d7c085126e021c1b5916ca14f03ac853476da1d21bac3b690ca9e2705e4789476da1d21cb437486eb23421aa4458876ca35b120c3f58b690d360f6c1ee8665200d2d0e17f83968edb25044bd8a0d142a271c8d68329168638442418d0f0fd61fa434d81a10ed946b6708848313be0d844bd894112022efc4fa8ac71f1a31741ef91ab98ca46a63328f50a34f0d841b289a89d7f088475f4b438e9e2d0a568cad1063546962788070a347271c1ad89f4a34319f411e519d8fb228b28cdca6f21161d443f750e98f263bec39c873721d206347f48a2f20ce187480150e98e5a1e4a868ce890bb143368668acc98b7120c51e4793817a1e4c34583b311ce2fb48cf82ab15760edc03884e5114e461a5f6c6eb0f2a2fb2473c36f0fc5237e0448085010e237c8b68c5a8f271e4c8688ef722fa13b447383d318aa06dc00b90e891cf3bdc8be84ed0b9e139447350d1817a1e4c345919f21a2461c8d084e504124672868c167163a2b342ef90d118aa13942758071233600528d0c0bd233e022404391870f0213943878285233b4674801519f89da1104386854122f9455e7fe828d03d213ac38782d30f01429e744859aa057237c8898c5a963b059c5668f3d0bbe3a240c6850b0c351e4e05e86a90dd61ba48808f910f26409c5358a3f02ca2c7430e81b7188a120c7758b950e9e434c387881f050a1a2c85e8214963b44047c8902702ca2c743458213041617642ef84e509da01c479c919b11dd2c768808f91204e05948158c45163940ae1e983ff214d2c768c9868a8f2740ac7c886eb017a2c7434582130416090c3c981b7036a0c848ab47938c3a3e4488083b10f252c764b5870f0e9e2c728cdc1b3233546760c680709c670054719502b817a40ac3458213233a059480185df0f8613941ff8f38a33b3e448809003031a18a43c9519b831602fa8cac56918bd40ae7c891010dd602f4345894f0e2613948ca81650bb240ac8784f918ed63e428cac01723270aac10a510189d61da4386504987d6412285ec5950b3603a42de5077991a2214170502b8bb22d2e1558e88843f0c0410f81e0951b01bc5a548db9e3601c22e8cb2b07e50d2e46f893311b624bc464835b20ed0b5600c81650bbd02f611e82d5069602f223ad1011d110d2e34e8a8c847b42f41a5823d0a2a11d42e8902b1575174685e834b0ba2262289acd73145d0d2e16a834b087a17442ef823d03021454815807085ab08f428a82d5226a01c40af8f38a26b08f416a9134a24f273411189faa17b449c3db90bca267083419350bd8ba208f485e8609226602f400e843d0bbe05a4046917ca26708f416a9132a17b449c11e85152179462e32e8b68a24f08f428a82d52326449c37d845d2329449e893918b23331d9c5465195817a46547445197846244e289ad1352201465688085d31e71449e8ca918b224e2a328c5c23d05aa462a8cac23d1d1240ac11e85151fd202f28c9c23d05aa11948c5c0bd226744cc7448713226b174c79e5133850a3a22897ca0d141e2fd450a5107944a440e3eb90e38e3228a285ece89220e40ae1508aaa8ba3174411e85cf151a3bdc167874f0032190485e861d0bc2110c3f4902aa17b174411e8aab05423a222e8c23d0a2a0b542e88f390179423e50d8a07149642361828fbc9e7f17dc4fd4d8386b627ea11ec23d087a0a1a6b7c9fb175b2eb44d94c3393ca07e44e6480181fe127236ac9f706b6272225dc5350a861ea2143c2bb1eea0b3c00c428185d6208211ec281017a12ec56685d70bb2400c0b283a105561edc284910709d602f4143823d22690a1e284910709d6021c143870e89770a046b780bd1ace12ec16a80bd100214242ea83cb1db63fa425e85970d03062479f44bb85aa02f414088010dda) (ReplayFast.packedGroup 6 0x1c0424c87830d5229248af85f7200a07b466b8b530fd2017c558875d11722a3c2ab8eb50cad476e0578a2aa3b33ff48eac4e51fd1473e05782670e02473c8df91d497ab017c55888b917a9475e3ad84870d292f56547855717a947565708a2aa39f02bc539826714be299c4eb86a9149228ac1d38a19239e2d4c0f6865d200a47464cd89611242472c3f651cf815e299c1338a5f13ae29cc524865d03da1aa4802899b12c22484316862f237a2a3c86fccd7156123d63ec8a60815f099c47a80af0e02437c4588a1323a628928e0ce892005437e13380af0e0246fc5708267144a23d61338701015e46fc47a860716361cbc05e8efd0b36062403883b521e523d61338701015e46fc3c1862911ea1ccc4228e6d1162437c50a8fe9144d437e13387011cda22c438b86a90cba437c7f491c0a1bf277c7bd89c69cdb3a2485380eb21bd23d61338701015e46fc47a8e6d116228548e98a269cdb2b8451348f58d52099c3c18701015e46fc31480bd238239b44ec88f51162474c4e348f592de24d447a849919ae3d948178b5321d20a4485380709cdb1aa413387830e0202bc8df862923a21e0c8df91c1093239b48e990a1237a19748c18b09239d474e8df8fe8a3a31aa457091c0a39f07b47b28b5319ae43a28e0c9c90cba12648e087e90eb61d745848e6d230627845168cd71f163ccc87451c18cba2c248c18b530fda28b46f28f6503da25fc8e58a0aa37f1cc4272855f08ce181428d5099865e1ed20fbc5d91e462e842cd912b213102be13387010c5202bc52d8fff14d2291448c8959132612643c1813119ae41543f487ed049e1c8c39282c121d102be31482670e0202bc0fb916e9d5b22c450941f783ee470245ac0151ab107de39780bd0d5246fc2c1849909f219743f4875d230607da2c1c72f09ca157c305851a83ef2d4c584865d0f0622d42fa85f91dfa43a40fb8ead0b062c3c6d4831f13c122d632a86531d6a323445a855708a613fc33a51c589ca470e2af851a815f18a413391c3148625544c789150fd22d4c3f6875d0ad202bc34885a6a38718a48e289cd0cba25bc49a88f52385471631484f90c52099c38084990f061aa48e2894d149624347b28cd703da46f45a990e8a39b2d4c6f887eca397335c6f851c9916a155a8e2c6a90c5247128e3d02d1be1471632e8b092306470e3f4875d0eb6470a46dc84511b5470e05787eca3831d1c4e451bf8e8e2882733ce670fd60ad415e8250a37b08843ae904ca373141433a51ad850a01c27b2c7231eca3a8a8c1c03d00761a62736c97306c239b28b7c7471449449655d9002a223139428d50e980be2ac445c8a8f0aae3ad432c4c058d52110c602823c81ef0a7c07b40af97ce3ef42b4819f015e169c198807d1182226418583e2a00b114c39186749fff1d1c5134e378b3616c476b4d0f9146115210fc5f719ae2afc41f883b1106209c13d821e91bf0d84820479380de4012133c8df04ce468468787350f261a2c65c90cf041e08146ad8d2c9a1f237c5174ba181c6166a46fd1a104ce1cd434588df21d2343c102820f1a5a2aec2728b0f00e205fc72a8ba10fd1343e8d082670e6a1a2c8748d0f077a253c3898d5b89ca2c3a687d16f19730aac39a8cb891bf099c8d0873f0f26237c34582131973082c6968c3589ca3bf246fc26723421cfc3458bed0fc61db61558aba84cf46847ff8c351c6e237c61a86f11ffe29dc8748a1d0eda29c453589691252268c8d086a913e60bfc62987d90fb61c5c38f85e104ce32e43a787550ea61c3c13b91111686066c0b98ab2997328fc53584831ab63bac687821b0c3a03d41a783d31972425a61acfff11be43a43b690cf186a0dac5174c35a34219fc8cf868b0426082c69688ef09ca01c485380df02ba434c0c68c349fff237c53b90e9143a46845178fff1db229d44f990c320813ffe87488df143a2824182876d14ea29dc5388a6b12d224a44d189db06b62b1c1eb83d51ffe1d4c7d146018c0217fc5cf4fff94d6088c1ad8a1d060a1aa419d8ac707aa0f5c49489a31a3a456c34d48df91be449453391a10eda29cc8748a1914da1d444cd896112421fac70886c90fb21c5c390871f0d162ac4102820f02da3ffc696515389da467c79185df03023bea892d15321d2237c50c807513de44941b58a2aa24b237c8748a1900ea27bc8d0867f0d16084c1058d2d09ca4494038517f81f223028a9c8df14ce1db4536875121d245fc50c4ed986f23122542c5b1150938de1b68c4984223b6434548df91be3124874876d1c6d40ae08480409c6f38dc5348f2f94de39be3a8908b0fd138de71b874f1cde1c34272862915c2419a737c7371cdd38de8d086a90fd61fa41e9861d210e38dc38b919f0d16084c1058d2d09ca13ac03891af02ba46c271bc7d70c961e2a624c8df21d21db48d086a91c6e1bc47978c488cff19fc39b8f349e5f460c79791530a5e1f9c8158a030ea22802815c3051d8e40ac38b8efb0e721f5c0b690a7235a1d443ac89d3148a0d6c2ff8f8d07e546b64ea90e514c940ae1828c0e9e5f2a643f587e9138a280c50083db05ba3b743ec8a01140625dc47e893d0e2e1c7c8cf868b0426082c696893309ca0294038816d10763cbc41390078cc61a52624ca15142e271c4fa91a30ea223443d88c489c6f237c874876d23421aa438191b90422)))) (q (q (ReplayFast.packedGroup 6 0x233410f857b074e27cc0fc83611ef61c8c392867915d609945a2421f8726099c0578a6b14ea29342fb83a713e60d8410f4941928225ee3a388cc9283099c0578a6314d6197453b894117ba31646028dd90fb21f6c38b85e1236e344c4bd4dd984ce02bc5318a6b0cba30145ee88cd077246da62cc0af17ba250450e88cd04ce1c044588c4fa37e2b82617c5b1201d30361dc8e8897bb02bc6e38a76971b15a47c34acd9c3a41645564941815e23344a08acd1e463fa4477899d8e62479a4a0c5e1015e23963ed8a76843f298c354865d200a27cc4b4892913463ccc4ce8a3f0dee276c60681f90896239410f4217842e07948ef48cd815e28ba448c2a115691e7e3038b6a8b0315a44fd456f908a1dac6cd454f8b021ed2226c01b01dd06661bc820d04d502be5c68629033202bc133854f22de3ffc4a0872f017a11343f1859b0f3e1e540c491111bb201c2226c6f7185e1aa44a0872f017a2f742b7872f0fd21d3c67687e90eba1d3c27c8b530cba460c3ea8783089a15840c78a8f10a222444668a1f05ee42da617c9410e5e02f47f28bdd89ca146c3cf87e292832aec2e787e90e9e0a8a2a7c629033202bc133916f1ffe1aa437b89410a9e1fa43a7823d1e461cbc2ec85d709ca13ac895856f089b15843f687e90e9e2d4c27c865d23061f543c18bdd0d92214444888cd08992f7667a82ed216e282a2a7c72f0bc22aec2a786530fd2151c3a790a3144d153e32e9183047a13e455d82910bc21f543c187ed16a61d1c50f8a0b0d92288442888910a9d2e368e7819892831cbc05e86070bb2175c79187e30b3613943ca861722560ed485a48cd961219745c68b99053638a42a7456f961e28822a7c65d23062c242288b8d173216142c587290ade392c02d854f20a607cc253811d01a911365878a1e847b0ed489241998c52099c05786f70d5206645338a5f147629cc11e8a190cba2d4c4cd8961124211322b6c65d16a611363f68bbb239508f60cc844d0c5202bc37b82670fd21fb43a783d30ada059c58e8f3d1ad23a24866823d036a020c43ec5bd0b2915b66ca9039125e1ccc42284ed1d123d2a0ccc62904ce02bc37b85bf033224544c7895514b628d45308cd70fda2d4c700856d14261b246f8885f0fb20a545ca8cdb0f6602b41cd456d84ce0664314844d0fd21d3c43e8a24833323342b68629015e1aa43f487ed058213e44a08959123229a450a8cd319ae3ccc70083f31d2e14b40cc8b37023616b24a0c4f90fda0f4c354894117ba28b24a0cb530cba460c58487ed1eca472c7998cdb033e25025eecfb30906336c59e80f5043600ba466d1e1089a18a435488cd14d219746028bdd0fd21fb43a783d31b2a24c40b38b1d1e7a35a474490cd10fa06d461783d097bb13b45ee815f0c121772466c56d089a18a435487e90e9e21f451387e90fda13e4160865d1612460c5a98f33119921f643e8fe8919b3b84646819f19b521f639884e51a5e0e8438840958136025424184a4847b08f476d8f4b108915b605786f7147a28dc31487831eca3ccc66b8909130625245a987e90eba43a2226c62904ce02bc37b86a90b7e113449089611336299c52f8a3b14e629245a9856d13de114432e8ae9200a3ccc81681f3173e20ec4568e1d09b21ed4181882708fa10e22b6ca730ada292432e8a190d522d4c8028f3323a115b61d38a2a889b18a413380af0dee092c3c186a91c3611342b688cd089a197443e892512ca28f45258c59143627c45c6829b23dd21f66278b531e4225344c3890d141e279417f8f650fb63ccc3f686c91be221f40bc8173063a07cc3934f218cba2d4c2288b8d00523d945cc8f2123061fb439291f5238e277a627c9091292260c5068a311eca3ccc81691cc889b264c48c8a3714b629145348f33205a1fa43f682c1089a2e7c454875f0a5a1494627444d97761ebc226456d8dee15b4466ca35118f2fd4521456d8dee092c3c186a90cba47cc4928965133e28f45258c5913e211445c681fb03e615b42828729118e233470e91eaa3e72f6c8f951f5a05a07cc5cf8e1d0f6a0c5618a85889c3718a413380af0dee1e0c8f091f512ca267c5348a61147a292c62c8a1b0cba2d4c5c6829b0fda1b244488e1b0e5147d613391f723ea47e652281310fb547de5ed8a42a3eb478431486a90cba2d4c7b28b0923061fb427c8bdb141e472e79991caa3c30ebc31487e90e9e47846f251f3821e28828f8c5fb0e461f5a4cec45113392ec62c5858501a62ec28f7c2ff03e615b43da8e1d0a0a231c39451b79d1243442eb84e5236d47b67998b9ea31b44048c68016a3d73af441f5023803e408a8edc937013a46363b590be97bb13b42208bdd1afd25ee2ec8f2305e601ac03780bd02d244ac0d781a50f2a0f2421283851faa166a4a0c901128225ec8c68a149197086c8268a268adb24944b28a69147a292c4f8865d08a22e342c281f30ade15b44138e1d093e232c418858b0e5203448ed51e989da0a8a5e0c0db178131665348a3d18b2292a8f3c4e51ff9463666b918ca3cb17dc49d4c25963a309400a51e389da44047c882d4a3c301b483751df9bca139438951dd9f22005a8edc04b09fe129a057c0af0e8e476a8e7c747145502be05791cf2196476c133870123a6477281ccd95207224ba8eec0af14e6099c52f8a670cba275c4cd89611242) (q (ReplayFast.packedGroup 6 0x2bc4038a1f196a1fd40c3428794d22fd4525418b89da0a1a0c3c76722021c3427284ed030e176489584c121e9061e27684e50bc2174c30d818b030e39b407a80bf037243d68c689369cdb1f6c5349195149532d63fb80ae98631004201809c8b07099c05787010b06342c3a38c31101a462481187671d9646343df870f196a0a3c8b088030692021c30e8547031202fc07a9165177e36943298f3f17ce0cec8938a4498631d9c4068ecb231a3c6c2ae806f00d6186c618912909da43e2685c0af195e0eac8c4458384ce02bc736858317a72aec5e9458384ce160c0578da90f7e2efc51690eb08323cfc513865d1f7a24ac4e645838e0202f468585831fc9342e1338e6d015e342c8c4815f0ece30c4880870f1f221764276828d05f2187432084770fea1ea44c291e51c0d39b60578e6d21d301ac3b390dd854235f2606c019181939b61e48cafa1ea02ba448c0150695099e1338891108a1ccc304903f1cda3b6c657489184ce02f4448903f80d6429a448c0af112201bc8c4489180e21d9c4484f099cda01c2606c015126d099e133884507763032674c0150032027c49d8bf511c5303605783a304ce1ffe38b919c84cf02bc3b38267181a203467486f705ee1ea43ff806d153a1582765c3fb0c82200a674cc0d017a099c38091c515c1303613380af0ece3034674806d00d6408c3878ecb0dee40fc49b80df22c224dc2ec80bf0c3a03d45f385ad1e122912765c0af0ece3034674806b204601b41338ecb207e02bc49b80df0f7e0e42765cce900d602bc3b3870f181a408c03682671d9640fe8c6864122561762765c0e500d60a3c8b080870bb2187405f80f517ce2882674c0af0fff43ec8c440f18ffe1efc07885d8981b30340368de4981b02bc1d7918884cf02bc13383a3900e39ba133c0af031a2a348c440f1a2560e8c20440af8e7a099c5318a6b0cba02bc53889691252268c60686fb0dfa092c354903f13e603c438b8a9f02da18347658a4d1f8e19dc0fd8da7180a166c76b85d91eb219240c78d910f161e443a98ce89f8f039c3b14ecb8cba2bec1818fc69b4f1d5482682b30f1903c67658c0d015e02f46d3873d207e27cc76580af14ea303452680f1138203441b1905f20f64372424ced1173d03c681f8ecb04ce1cf460680af0df61bf45bc8849070a014405e8b0f00da444421184c301e121265388a6b15760a443548a4d13e6178455f811514c619744b489291346434c2c285870896034c57e90b31b6a2bec5588b9f0c5621245568a8f044a4132859c66717cd21263aa878710922a3a781c0cb11a53b2e39e8a2e9a27447c2cd473d8e7a099c0578d128e7b1cf48594afb8cba2bea6d3c6070b3641ec5878d0989ca447a57dcae711a619d253cca1912e715a46e2473d979a30344b980af21d21aa413386fb093240fc684873d13d626e4532871714f23b2c5228a9f02da25644c987591b4e1ebc32f8fef203e2bea6d3c9eb0d5229e448c89591546301433a81fb0b3618a476b85d91eb219240c78d911b4e0fca765d0db156e28524b9c6a904ce02bc37e86fb0932303481f90e90e2e092c54f816d12e63b2c3a8865d16122b9c7518f030f1a396c8c1893f167207cc0fd82b300be20fc21488a310f611548e3822a9d9702bc13386fd0496303481f8d0921d21c5c54f816d12e61974354873d180a3a8c76581890b353b2e38b89bb0cee0d8c4ae8997153e05b45238f2b11a525ce32e86a913da39644b988f90cee1e346f48b39052e074c765473d8e7a2aea874c0bd04ce02bc37d91d123c213948749110a3c302bc60691d122e9436e1b180d121b54746684903f181a182c58791d0a3bf277c5c889aca3a3181c2f089af13c22e6c51045379322158c29b870ca39f277c1b189aca39b0b2c0f38248a38f2b9c469810115e142ce53380af216545be6018a6c9a13099c05786fb181a342458780610c16139405e851b21d315648be50a38b62165282cc60b0fc5342660690e921461c5c55b8a2704ce02bc37d86fd0d5241643a880510d521e3459c916f1a11428e057881b21461f8c606516f8ea20ddc8b850e9815e28a2851cc0d04ce02bc37d86fd1576428c1da82a721d20ddc72a9170a1d301441358a29144e086c59c50a38eda303281fcc0d077a3034057903ea0b307ac5738a26a07f206c7374f4b8ac6132a737cca9193d303613380af181a39ba70dce1b14e13c8615191c09cdf29c45318e1b9a0629da6eccac5141130360578267181a344e52e8c59994e296a627c07d1b2222248224c0d84ce02bc35486fb093243646068d031cde29a25e2cbc50fdd30364cb891d12ba29bc53290870cba3d9466b8f3323ae40bc8744bdd980629a25e2c3d3043603d419a802f140d2ea6118903e92f70d5c5d449418bf61f5a466ca6514b629a410fca450262308a057c97b1282187413380af14c629ac32e89691252268c35485bf14ee087c37b8a3f180a23345ed8a4d17ba287466b8c0d13e60bfc79987b51dc221745e28cdb1d9215d40568aad03b60e6a606cc0d21792f765318a6b0cba29dc51f861d12d224a44d18bc5172a336c7648575043603d47998ee1155a089c504837107d60d3a5a2c7a91d861c4210fc0af14ee099c380821f143a23344588c4f1b8d087e1338701093202bc4ed8a77128218745318a6b0cba29d449489a30d52) (ReplayFast.packedGroup 6 0x12d44ab4c678c123a2477d91211c81313e2ec858312af056477d8957222244aa561ce8904c713ac151421f841e39020d7c3fb19ea027c00c8017002a3f7c49d88d502930c147e640c7815e06bc5348a61158606bc50d80f114de1bf412586fb015e05243a787bf140e0c142bd8a6914c219744cf8965124a12643548c051bd2413434a8487090a2b5411480c707ae319c4bd835d13e22a144df40c794c2267c4b280c7191a1c7444e84551d4505260d78a6914c219740a480f1015e200c60290f50c0a44547c88a2c835f03c405786a904c6087c0d7874f0efa1dfc87487db0bc21fe420c8f230bb2175c596904d02c61c2c0f5821b1f2906be0788263015e05244018c391e462a742ec85d7035e13946278c5511970abc3a64263815e03c48ac91030efe33a43fe81490dfa232c3ed85e11e4617642eb816302b20694272870b010a01c4178913904c61092465c0af0efe1d3c07886fd0d52289488385e11e4617642eb816302b213943858d4900e2232c89c5103815e03c48ac81491006440c1fc83fb19d1440e5129161035e17642f09102a2c311dc2f09106a2b3023423b86050efa44562758c94a1d300646274d179a2e01c2855cab505420f320d4c1a90366050a7b0c71d0cee0a5c3c64c4f802a005c0fe91e50fad07f600a80171ec223520a4c149015e07f45348a61158719743df908e90e3040c4bd41fd81e2052405787bf03fa087e532821f14b507f60fe865d23ed07f60fe829f1a0627fc8468a42853f424c6148a0283fb284c50b8fa9141d06862728ac28293068407886fb015e207414f8a6914c2197460281490bae13942ec859b0b2a16c45708ed6829329bc3f990e8818f298432e8695090a121c6f4904d133e259449283051a3a08a456a8a95189e32342ba814910e2227405b8455018e07f485550e99d1229a43df8a0721d20abc0c78e890546174c27682910c0a178450d899f12ca24947228931014a2b844f88357222a26fc041c1070105445618280ff1da20cec7968d91044e194c46086271e8143a674489851fdb0abc8944f9187f20fec4c2429f815e1fcc14f4ce98032005400b88d50042308c2f08476853f0a7c464cc391e46176415d815909ca01c4157912a853f30e423b41a181e202bc3be84eb0342325428c85d6834313ac057877d0e1903c605781a1053e43a405780f1053e06847c888c90ece1cb46744f919e4202ba674cfed23c61c3c719828d21f52fb64068a2a968b1dd41fc8802834303c4057829f1192068430e863f0c822d14374872d1f2247746744b45815e1ba437591a12071232639f8bec834303c414f8b45015e1efc37486eb0d521d9c3968fed23c61c3c880828d21f6005404f8fdf115e00d447188c9113624ec241822306b615a47cb8b950342317434d87b10cca3d446a5852f18c943ee2018b1d01092fb640388e6968b02bc3b3872d18990a7e0578bed01e21ba4320863f053e210e3b3872d10862d1438790bf22b23c6c853c349051d40e63b3872d0e1e207c85e896a97db02bc81c829f18c50d1e0d2817b068d1e661098e8921790a7e07891a1015e1e643458795101a1ba4387870d17da028c14f81e509da46240439161214e037c05f80f5143e289c8ca8a20a07303c48d09039015d35be52291271add40e63b3872d207143e62fb89e4a1eb17642cd81af216940e662a8fb78e1e12f6051868a81e302bc25e80f106de3eda078c4bd01e202bc81c90e999623e467c8884502be2ae281cc0f1015e12f48748b1d18c61e643ca9038a1d303c405784bd0802100c7198f2189d63a448dd8a9c9cdb13ac79041878e5e061a25ec0f11432299c52f865d015e12f43df8a05060a22467de8a48897b03c40578e6d101a22446318cb1015e20343ba82ef103e12f44229129231122460788e6d015e0fec1fc8e331962224474850e18aea18ac54a4e91908a4402736c0f1145534461ad8223060a3442685c3050f6a15cc2ba8ad5152a18ac66d49838f7e200c503874f17f502564c98095130532d608188c0995f005c00c88d491b71e6c51a48c7952a1a62199c69906661ed23cdc8c714b51c068488b9484cf15d441140f1815e1d9c13380f10f321e6c397884511b602bc765816d0e2e1aa465a861d0c7e063465783f9097a1efc27c87d912ca29a45308a4b13e2281c5f3810115f512f60c4859b0b2e12f42de87010392331e1c28424996b3b2c40183f9031a2a74657c7d913092246304889097a710046ca808691b703c439787fe912317640ac8477a1c2160a078c4771a1602bc3b38477101a3b2c8c680f1017a099c421889103162a7446d86f717a60d24261859497a7005467a8ebb222a356246dc0af101a1d9c3808b4505ee1ea22c1c5830bb12246057880d10861d9c765918d0c12236c5a286f70aba207c76587bf10060f4c1fc8c89112111de0788bd30f3e11dc6574c4d989a4702657c26707912f4e13380af100e11dc1e44583a16a166a23bc0f1015e32bc744900308ee062c54e864123b503c605787670b061bdc078880d05ee1ea44218b45968a18fc2b04b458ece200c66391011d2103c605780f1030f43a45e940f1815e1d9c0c385830dee287c078861d0c7e1904143918d0fb617840c58937002a0bb43d48b450ac209fc036918881e31d9c4018cc70e1e315427284ed22f203c20c3c5830dee))) (q (q (ReplayFast.packedGroup 6 0xf0c64e87bb0adb282c5178e5519c10f0e40783c315763fca06fc0c70f6e037c50a8a6b1e062dbc50040df818e1edc063893d0dde1bb406f856d0d5245ea49ec0c70ada037c49e86f90f6e427a49ec7810ada24f45378a61147a29dc241893e927b3c0c2b6909b2176340c49e8a70a18b005446a50bb94c63d2c873496786a6259a854d16b14e13ede537875114ed3d2e52e875114c52ed6046911c950b14643a647cb949a19fe5cd89c081bf031c3db80de8a6f084c72040df81be1e0429b867f018e1be42b687cb21fe02f423088ca8f97031c37c83810ada40fc5428bb50dc2080c3e585950c0a3a245708f35223244b485490aa976b2e8407191331d112a164a98477092914de06387b70a6d1f3602280891e9514de33f856d0dfe031c29b80bd08ce1d3415687cd1e6914de2b680c70dfe16bc54285950b32014c3028e8901c61f345da8f35054214dc8cf8713099613ac24b4bb5855a081c8cf86e08f27005c85d467f8cfe1e063db80c68cff2ed406fc56d018e1eec37786ed00ae46843e687cb22a61e4c33f868b041634b427584e50f0201c40458087030a037c0ae823f022202fa3c0c7811f6d426e84d8a1c976b2ed42b680c70f6e3c2689d8a6e995f00546574df79bee298a5dacbb5018e3c2481bc7b714c53c262b68bb5018e1edc6fb4f038f76031a6fbca711f5229325dac56d018e426c4afc7bb12bd25de3148d6d13fd257e3f28ca7127b421c787456d818e1edc2b68a6b0c521eec8a5456d818e1edc37986f50dce1aa42b68a3f09061eec5da456d818e15b46fb8a1a8f3703a41c185b312bd15b6063879b0f6e1bd4373856d1426274445887bb206e27fc4db83d921f915b606386f30ada28343dd8f088adb197406386f50ada120c4e387bb18ba27d22b6c0c70dea1eec78184830cba317435488fd12ee24f4314856ca06f03a42d99037201d41660f18042950715a4510479b818e1bcc3cd8f510f762a0a7a8ca0f1ab22832541c6f315063c263148d6d13f12a0e37a865d150539be2418c5c95071aa45418bbb19ae3ccc6698e6f1e072dbc4e24e6f8cba46f4241918318ba1a544bb875b15651e6e06386e70de628d4314879a9ab318a45fa4d49a21a283a676c60719b9255e3a490588a970d4c4f742818bae152c2ef40c799da031c0578281080a28aa140c0c719da46840578f031e462a742ec85d709ca0a043bf8e3302c60564737428181e20a0438180c714e633b48d08957149217dc7434281815e3c0c2eb84e50bb22a747918d49018e33b48d082810efe38cc0ac821f00e10a062728d591df61c240ac815d1c6624bc1fc82809e07031c2f08e878fb629ca737c92f00e208247204e3781a63c0a676c0af19da2de46a44d59a25643a47194d49818e28aa676c0c714be03c45368d0314e532466488a7299d32c7c34582ab078d32a61088fca97f7181c2c144e7811a431223bc08d003a139c0b485de888b0c5c4f040c7818e03c422286fd0e6a46843458cb9129e1c4c27284770edb1764155817f00e111de06380f1088a1bf439a91a10eda1a2a222c0c7015e11148d08735043e10143458abb04220f1c0bf85d8888b031c0578b79015e111406384770fe6337223bc0af088a031c23b87f31cdd11de063860708ed2e9e32e8a26888b031c057844516f320245bc49838a0246e246fc9e90cba27aa222c0c711be031c222847788ee2efc4c18a13142a3f345074983944a289c51089e10cba25ca46fcca9186a175a23bc7bf015d111630385d908ee3c8c2eb815909ca2a7c89542dd8efa33b2143c77f0139031e06382870de21114057877f0efa1d3c35482dd124a25944cf8a69143626144ec818f1dba1efc3f987fd140e260c182835b04462b1c7a8869b07aa121c63242dd91be031c14386f1088a02bc3bf877d0e9e468407886a90f7e0b74757868b01462aac38984e5174e082c109808500e2058c8d84ba79b4a1f6c8b4904121f10b7667a809f0032005c00a889b23ca356445780350042335c3df87d705ba3b747ef871f060a0d6c5d388d091bf031c14386f1088a02bc3bf877d0e9e1aa446f892512ca267c5348a1b130a27640c787bf140e0c14111835b17f60cec6ce87af02020f5462748df815e031c8d084450efa1dfc14386f111be3abc34580a30e26139467482131e1133a63ed85e11d0e38dc2ec48df8b0633d400a8e891ab2390446f82131d750a1e05780c7234203c43818ce90d52092c2228d49050e43c63df8a069a934684057877d0efe03c43818ce9092a254c6a48eaf0d160814042816318721762757c7171df61c1c3eb81590bc2176a674c21f236d111606391a101e21114381895721e202bc3df8a07088a27641ad8a690446286c182899f12ca24945258ac707ae0f542b4833b02021ed4627c6630cca208c4608eaf0b4d255e63389570b05111687880af01e21efc50380c723421aa412586f119d2159424a8c4f050f28f4534848314de15544cf8965124a292c7cb810301fe04048a484a5050e11140258627152a20c434c86651559313e6338c4ea1e302bc06390f123421f6c2f085d70bb23c8c27290f501162d3487450f5969a3eda878c4eb0e1a3bec0c68a9ca1d342fc26080869f2b06848784d49802e005487b4ce9811e13ac13187150e1a0a3c39b801f0397159c24981ca92af319c74385d90986) (ReplayFast.packedGroup 6 0x328e8fc8a6881e71874187865d0f6e03cc64e8d1b143a284c3f487511946285a68dc7b701e6197468d912f0c3a2f6c6fbca771f6e1fa268dc30f1a361bcc41c88b09a37187418788db0dce37da651c6e7212120e640a838705ee20e432481b71a35255e39a8e430b73028c38740f38f6e03cc2dc8ca3145d03ce3db865d061e16e44ab80f31d5916e62dc8a2c99871eac66187a492e743dc5228973142943de729918b0f6e43dc8d8909aa36f329c50e51b192e61edc87b912f8c3a291c6018a4ca1ef187487b8a0f236226b48ce912ea3633d6c8d7c7bb13e946761c485b51f4d43de3db897321ed37666ec89c0a1ef1eec87b5179802a00648bc518b941625cc5104d278b6a014437c8d970c9206d40d58d26a313005400c801711c545ee3df89f6a2f3005c49d4957901e1b9c4ab40f38dea03ca289c5130ac5459689581591df54586178820f12d9454e2348070979f13445e784d29ca7037c5248a670ada454c32e8a5f1ca645643ea873522661a142348b0ea2072ab4432889d220613ec2aa8456a2b32f6c539515381be29e653c8a48a283034c2fc8586a27736d489b8ab11c5244e60698586a26f1c740fd8ae6a26729cc5f28a5e989f1ebc6274c698d7231a283bc05120ed13060b184c089e7392427950718672040c080907097ab13e45ea40c99c960322896c019228133863558ce09a231aec68848439bbe210a612c167184941de2d89136893700f424d4ce79fba339a3e6c03f0f99130616e84c09b4f1aac6d34099813241da704c2231c114486356902e80630c3c01842258cca08920fec01903f93c8631f8f20a23b1ac48de5119811246ba227c6c1089d3f1e3048fc68adf01ac2b74bd38efe2f4a0ccc2f10331445617f839a99133224791413d86c204f25a2c80d1689444630385949dc710f47714f49855e3d22886cab1173e2a3c1128aaca20f1efc502496d870a25b2881c5691722194c32d862b038542be72d84569ca7037c51542258eaa089434b44d98ea62a3a21cc4390b4e189c26c4e0f8fd21a447de4ddf8e5a440257dc6ad1b6a323c7078afa99bf02a43934be58e6a1a14097ccdf0d0d037e5f280df025e328e64e8a0b1caa32747294c0f8e6a32e43434be58f6e037c64e8a2e95572aac39a86850d0e11a41078abb0ed92aae69887e1081716d42eb899108151f3e23c8ca2898b424c4dd90871bbd0e7e7538a00848f29345388a6314d61e0451f412f8f6e037c063880f12ae03ce3dd872f101e2dac55d82a1155642bc1538825092e1e943b582ab073e03cc69885b5048e1f4c267812f026a1c4c0f485d3017e00fa079c80f16d61cbc55d82a115560e7c1e18bbf215e0a9c4128497055618342f0874701e6282c89a87130ba622c43d68aab098a1f3c267826103d200fc05f8a21181e2f944f94c0f981e1f2a262c7d3098a09d2857c60b0c1a2aec59982a71dff1eb4412856092af255c39f8b6c8d6f1adc35e86b513a91ade51c86b713952ee630d821104ea09c4175824881bf1edc06f913d0f76037c881495f8aea2ee230dc20b1dfd037e06380df12be42bc78183bb0e86186c87ac5150d0942be3dd90ae9d333a644d350afa1ea286c50387b7215d43d687a91038f6e371c87ec6291ea90e2e2da838aa1ef43dc52650f592be037c06387b721231cb43428df721ea43e445889ad141e45a48488b9113bd43e640a802305ee12e43d650f796de27ea87ac5b5023d37de6fb898c9ea30e04706498d8e5a1a1434390c913193c1639686850d0e4324109820b1a5937de39686850d0e432410782051a59337e8648c61859e35624afc7b719bd16e651085f721d5102e1e584c9087e14e424b437598c2282206fc7b706ea037c466437581be3c2406f909b068f257c6fb412b855601c206fccdf01be3c0c095838706ea0e248738cf7081617dc2dc412b81be3c0c0958a1514d2291452d8c9313d60bfc5c6412b818e20543e980df1e061eec2ec85d7177e43d478285b502563d441a38a4a9e0b3c1487950f58fb643ce530865d211d3ffe5648a3e9ea317dc5268cf705ee33942124f058bee33dc17b84e509d615843d687070f553c0e2eb817d89ca2b82077c0bb02fa03ba6b9c9db1bc2271206fc0df102a337a6acc0a30e25037e06f8cdf8f7632b65058a2f1ae62c625bdca091ab227e2140c5190501037e06380df05ee0634422861b050314443d640df818e037c2f0828116f60e242dc4b7b8fa616d42dcccf7116242448ef440b977e0d1e7e68a608503037c06387bb00ae0a041c4840a85032a343e985b9031a186c748906f0a161dac2ef8281068e24f668c813a81bf031c546837d0fa6262406f85b500a60eec422861b1d22408c2af84970999037e1be85e100ae16e4570806d0e62142c74882cf0bbe0a041a3813b01822f5c06f47d1a11632ca06fc7db1495031e06380df0ada337c30387d10b2e17642ca817d153e02f23c0c4830aaa32b237fca2513ee27241118f048adb1e0406f80c70ada2dec37790f30f8e255c77e456d9e0624f406f80c70d5215b437c86f5213e2efc37f8f51142625dc5314f51993a338451746ff94ca291c7e68a5c8adb3c0c06f80c70dfe1bcc64e856c8dff037c37f8f511ffd439e4588a149ea324f47a850bb947e434c5644f51a19e22c47a8509f993a289a670c7512316287a49ec0c701be)) (q (ReplayFast.packedGroup 6 0x6401f49798cba3172204c4e7081202044bc42e584fe0b9416b50ad81ba166284fcedb0e29423673784830f5e2eba842c4ed16a91dee3bd871488ef177c2eb818108ed41b62c085a6a00f27fc08c89b69af727cc5048119138135be14287330e1d1a8e35187a69a4f27a417e89fe9897290c6258a6299971ee410b4ca38fda28ba640c2ad0431075e0eb89f2984b2b841dc84e50e6e34b2610c2851df61c4a5ecc05504e92cce17e8bd8965b26e465389ba95b71a241568684950b28246658a0095072a0c0b28b1d188a0212541c08b011a42124cec08d2119266648a8955131e2aca4c4cb2d14c5236e17687ad846e09ca164c7ad0f460b2417c48918c1a2cca3f7c4d1099e143c2b147d18dde0e0465146b78d6e29944e986cf146d102e28d8fe4848f0abc1e8421793321edc3f78217048e1d1c3dd840b148a27ac52d8a69192628042b489888817091c3dd87ef042e1f1406f840b021e279452189cd13f60d4c17e87d1233a35ba3e8c9fb0cba39bc518440b8ad2091c3dd87ef042e1d1c3e280df081617dc3e888910c5227cc85d8b91233a2702448cbf5102a22448ce86f30bee15a46ec8bcd0e9e308417a906f00da3fa2448cb7b1122278a3e8c9ff14c618a47ad89b7233a236a205c5692116102c8ce87d0848f091c4ccc2170f8a0e9c06f498d9a56324c5eb480b8bee2f5a33fca631e962f32205ca071eb626fa123c7b70fde085c64e8d2b227a17dc3dd880b13e64354123840b0cfd202e2fb8569101627ac52d8a0113130bf47c3480b9996329c52e889113d9102e693899908151fbe10b87c501be0e9c10b87ef0f8a037c3738ddf15561cb4405898d126f410c7f4480b902a1b9c17b90f9170a1eb23f7c7b7042e1f1406f880b1fd10f0e1d58efa842f1f1406f87ef042e0f0c4ce8de487871f1406f87ef042e2a143dd83c3126e059c56d808d13122a0c6f280c10e6213946b385e117ae288256dc015219a3d248804a8382ce02fc6bc8c249313036c08380be926f1f1406f87ef042e2a1449b8a8313112a163b5828b20d9262627687ef042e1f1406f8989011a0aec16a861d1bca14546408952931300641d88e90842f1edc10b46e1859e423404e42cf9572005c856909e842f401c3e280df0fde0b3c146821722ae1f1406f83af07623d243708ab4842f1f1406f87ef200e0b3c1d98203040e085c6f28a850a1a2b74370cd6b20050b3e3e280df0fde0ecc16741a1834201c2167cde5075e139416786e102ce0d0c88b85de86871d345428ada859f13b4167874d150a145c79182bb1af61922167c4ed22ce467c16783431311410e3a08cf2a00f1edc80348ef80d6084c56f48a7914e23ba803c7c501be1fbc7e086e715561cb4343820b1bca13942318515114e24da7e0ca271452329c517480b8e6e1394167917d22ce0d0c40585df02ce461a7a8c6ef1ea134d63768d349beb1a2c05e86869ab71ad47e04abd95d612223f7c7c501be1fbc6ad8abd144228b43db8669145e37d44ba48d989f2194c29288d90ec12af63a78735200e1c3438790c9050a0a3455e4d5b979a356a803c7350dda1a142348fe49ab71edc5174ce1890a401a555c6e71c7d20162218e3e8fdf27845128a21208620145138a2f120a25144bf8a291caa15a43148aab13923f5c3f78c110e3a450431485690b4e121c5588ce1223a2a3a670c19f15e12aae5139043145228844028a2f0c5233846ad8aab135e3d6c7284bd3838219525e7c6ab226d102e37c80510b6a2f3c2054aab8df2349c55548059ab61f1406f880511cf2adc47344038806427a200c401213e32bc55ccbd302ce2ae284fc165188a4232200c401215a100c00c90c4a11b022c32090fb210b13b416a4bd38efe0a2c5e984ed0e29410e3e280df1ab6203c1b78f289ab7278451687b7145e288451287c501be0e4c51385f71ab637de65e8b189ab738444a2897f16322f341608891168d32e63f687e907a61d3c6ca48918ad23f6239ece37062d1b0e8a58a6a8adb040c8ad40f38cba30a206fc0df0ada29d450c80f313de32e48af873d0d86303c8ac8a488d8729245338a5f0d8629cc3a3916e8d8715a47088961133624843f68db5239515b665c80df220e2864448840514ce356c3618a6d14e629246fb861d0ada25d2782c3791c1937de4b0899b1242199433185690b5204045568ee69ae31bc470646c3901a1d9c6ef8ecb0d8638ca6add1071492423450c4891a20e299c1828a5f0cba224265cc0df1455328e108861b058929e639a8cb9181e4684345434795761762162c27504e20b1412440df94f232746518a7901e6356c6b88c9d01be187432e87b7068e29847828df6868f03cc53c8d711ab6410c3dd87b70cba0d1c8428a12868f1edc1a3908581be187484f90fd2109427e6b586ed212320dc570504381e629e46b88d5b17b619745218f058e5a1b9c3428f051def11a45704d5b81be277c6ad87b71d5b27cc729ce59179935c66b88c9d0f762f6c8474d718f6e1eec52680df0c3a35243f64d5b8f6e22c437a8838815b02b46714a799416037c3db87bb108718746b88a2e81e703cc5338a491ca629e432e8a5f1d5a210c8ac87350e8e3bdc6ad917c9087297c20291588d871dfc40682ef0e5a1b0c4214a7981e629e2756c0f31455346e1bb904292e7075c3e940f39ca625cc079909f01e6) (ReplayFast.packedGroup 6 0x2324063887d231602545df89f1124a28f45378a1b2292281c241844306ae244c2f08c6717ee2984313865d1a162cf223bc9851d763f7c3ec8f9d0e2e37fc0fe41cb83221ef454e84eb08ee18140e5487d94ca21f44f547398f7a0644063860719da176479185d70eda1394370c159153e1fcc8954247832247041d4819123820ed417382470efa1b82123c19123820ed4035824718990b9e0c887bd0f6e022c55c877f018e238c3b6894507f2254c2f08e8922521ce438b8a7b05ce1f5c51e42e78116031c3b6899b0fae0b9a4cdc7d714d1254e0c8877f1572022c0478f230bae17642c184e522c643a24a2c7b70efe06440458ab90f7a031c3b687bf056220745138a1f1006462c62a8717012a254c4cd8a29202224144a28ee715a718ac646499ba31624144a28a2913ee3bb466d8ee70ea62b4a4a9c7bd0116064455c80c70eda28b2471c2b103221ef4471918b012a254c8ad899b15ee242451c8a3d129218ac3138fa295ef266c0c8877f12a60fe48ad87bf0f7a238c8c5809515720ac41738af712ba24744f687db140618ac3138cd70fb217ec5478b571f392bde61c8ab9011606442c1844318f90b9e04591490906110c2c18e8918ce0b9c13f8a61233e0b5a4cdc19112a6456c3df88e323161ef455c80c7056246e44cd8a3913c628348da87d915de1c5c38c81eb0d0e28d24cdc9530562238c0c8915b231646e455c808b0f7a2bdc61c858292a71edc3de81911572031c3bf808b0eda207440187ff18a91db63038bfb1e4643fc236876d1c85238e3de81911572231e0638a6513d632ac8ad87bf10fb29a450087d91f3a1c5c38c81eb0d0e296a0c8c87d0c7e1ef43db81911962231c53680f122b1231e3db8191147615543de8a670d6a32c455c8a19090621f47f58a731336248430e857b0942231c22189ef1c3e42f2463c2ff092a15543ed85fd0bf61ad424184598942314c3ec883b0e32228422c44958cc63c620c8c87d0f6e1ef4320863f0c3a06443b380f1101a1efc8ac8cc31fbe433400a9189002e027c17b88af11361ae424188b50162088c2218b3d207232ba0c8c7bd0c8218fc30e81912316025424a90cd002a462400b8eed113600843df848319b62e5476487531fbe1ebc2ba8103118d12563de81912316025424a887d0c3a0ac455c8e352372254c4848a391dce238c2f08e890b9e1f5c38b914e91c72524484887d157238d43bf918b0f6e1ef4320863f0c3a42f42218d4d20fa12148b190bf11c602940718aad0b2e19942de837b064e30940f586791469458e28b8ae0a0fb28e448480950b5a169c77587af0ae61d4c3df869915aa30b24a9c61d0f6e21f40c882b123162ae471a91b90efe12543de8953217a178474485cf0fae09fc38b871092a7110c8c589529d17178422190bc892b06448c5887d0c8218fc30e8e8b1c6a125486680152312005c4c28e0119ae22bc44d80350042336c5ca8ec923763bb224ac77f056221f40c88e8b1c6a190431f861d0f7a16fc04a91b9092a242451c89e3141a3b9c66b82ff0fb61f6442e85e10e2e062c85f88e3014a1c3c13bc27722c5310683e839a892b187443e81911d1638d415891b90f7a2bdc61c849495ef110c4a9c09515ee02c43df8c2c892b1ef431f849512a618743db819110fa3a2c71a82b123721dfc32087d90e2e42fc62051bb8aaa1d4c3d785750cb2314c0c9910ca373259451e8a6f1dda120c66d84f70aaa1d4c25286590326046c21b4e8b8c8218fc30e8ab9219a00548c4801721f200d435c80210906336c07f855502063bac3a9875509ee3a2a0c8c87d0f6e1ef4320863f0c3a15ec51b8a65013e2fdc365855505622ae43bf85e11c6a28545348cd70bf6314c7648659237242f422184a108fe0fcc0ca8193032216a43d98398a37324644c9883b114229a44f582ff0fb21c5c38c845909421c3c23f827707e606541cb487d8f6e21f45154e499db611c4388850f1c9146c68b786b90d761cb479d89caa33f086c59e50f98f7e3f7a43ec87d08861ef430e8a27143e1ae404a8905016245ea43ec63f10fa1d9c3de87b701e2467c87d864121f1467e3048e890c0a173c42285610e22450e14e87a6a1f312544a98a2d0fb21c5c8c6809d188331040434e4985861e9a620cc410b3521f63db8a2b0c3a287c43e85e117ee28a243ec7b710fa42f422187bd144e287c35c861d012a1efc6168a2916b202c243ece490c3a450c43e85e10fb643e28a1c7bd2342289c50f861d08861efc8cf487d8f6e21f43de863f0c8239248d08d1309ca0a1c24a89530b3628b406e80e70fb201c438b914301394686320863f15720272724c6070fea39243f18a9f02fe06242ee8edb1f11467e35c809514fa2efc5808c2d01631ae42418cdb1d922e542508eeb0162040c3d78525118d30b66168a02a3171acc35c8a38a30f089c4af42f385e6083413a4be18a8e2f82104c2090d0d45be35686b91469456e4048ceca1ef0ba487b51598eea20341778cc2a2af0dfc7064e35901238d28a5ca6113e23dec4ec51378d9628d2897ca6d14be308c53946c18d82297a88bca6f0d7e2982883c67d017943ee403879e92cf297c4eb8a19140a259c4f750f994de2fdc51e4c419882165287bc5610f4d43562c780be9e8b3d143f750cd8c7e190400c499d933a2ae475d8e6d8c7e1df473650c5802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c0608563201213240938051026a11e424b801f09da322412182a3069e1d3c4b38bbf048e26845e84261806e39b416784030d6d04463de86051d1200dc047808b15721dfc2b180c70f7e319c1308459003a0a8c08884970ba643542644459811e022c55c8261018e09fc3bf80370f6e421404390bf092e0ab41548053104208c41fc838d04d9098606380370b62166426480dd210a125a0fbc191006e1edc54e8f230bae1764272899108b240fc5d080710a6e37942c180850f7a081c14180c7092e390484a81e915c2133410d82611e6a07dc3a7874d944a28ac8328a268a6f022c55c816888b306443b6803684cf26dc4ff81bf88ee3b9a0ccc497099106460df81910b9e0664744860918ce3bec720877f1ab106661338191033207f6320863f130a07f43ec41998efe207a0c8c1bf006e1ef40c88c2f207e2e842cd911f09da13944c8845900e214dc320863f006e1edc029874d00fe005c862819901391d36043827f232d1a265df89ed127226a44ef89f113ba3b9c565855187ae11da252c06d00d632543a684ed228d06460df86410c7e00dc3db85950b6206446588cf51d76237417f8688832306fc2cd911f09ca00dc0c8855101c2129403845518b3616542d88fd488671bc47fa41918efe06fc2cd911f09ca13b401b82670c8218fc0c880e11fda01c21a1d0ef0aa226a20c8c5950b62166c76b8191010e01ac1a190be837f099c320863f0c3a1edc55c82cf196243344c28015004222bc44d87bd037e17843048e890b9e30846118400837f2ae404f82cf21f200dc0df899d185e00b41ae88dc837f2ae404f90f9006e0d5c016c5950b3616c406088dd158a33640168575086633ec24381bf1529099e01b87b70c0e44447c485b10f9a447c27287bd1dfa3fac133818919d1099e0608feb0c3a29ec3df8a2b144e13e45df8a7d16022894505865d2306278403389f7135e33642438119158a121413390628f9b1fd44734799870a341a3b6d0a31a6d1ce6105868a8d6f00643e646b590060ea440e468986c6244a30dc1bf1b21116621f8d7687d3140427d8652848f091c5344209891a1102029c6fd00a613320c8c5951efa166a01bc2090ece1ef40c883e9018e00dc3968ddf170a1c3c0e5c6870f4e0b0c05140378f6e00dc0c882090ece0fa43de80c70396023417386090c0a21142b08bed0f45072e3db8037032208243b383e90f7a031c0e586091d1218144228f2121ee38ca0e5c19107d2072a104c7b7006e0fa450c87bd0322031c22c861b041218247448efb0d0e07ac109820f13de275c3df8aef06a62812104cf230bae1764272815902c601c477d8209125d186e3db80370c361784303912e8c371ef43db803714ce297c22c8a3b0c361d3c5e5461b806e064479187b70bb2058c49785d709ca056403884a185062ad222cc459153a1df4561445988b21edc01b8a3b14da15543de8a670d6a38cc24184a10c123a24252cefb225112860c883e90f6e00dc51d8d210b0511663de87b7006e297c53683e90322031c3b68c9103950fa601b81910f6e470455c8e6d076a0b6e2018e32848f29946818a5a829f0fc4618403783221ef43db80370ece03c40a782db07d2091c3968ddf1c7e23bc41b86870e1e466486890e90145113e27582a10e210b6e01b87670f7a1edc078814f05b6064412383e9811a0b9c3048e890c0a21142b091430e1d0b9e79185d70bb213940ac884522550b6e3968ddf170a1a1c38787a701460bb44a74247806e3c8401b814f0f7a1edc07881910ece072c3048e890c0a211472291290ac2303440687a283973c8c87f8582829f06443b380959ade470201bc7bd029e1edc01b86b714f6462c6a18379144d00de0a787b70322091c3de80c705ce072c22784590f7e063c04a82db006e242451c8949141a27e47738305143e0fa451a847713620dec30d8c2488ef03fc1ae8f2d17250fa638c89a51d16308a01bc03707d2110c3cc868887d302546168c7d123a420405884a10c961f6a01bc095006e257448e8a17210229745018b3d0cba0c146858223044e1ed42408f4312be311a01bcb591dce155401b84830942110c85e85e117ee308c31389ff191a1d54114869a85b71edc3de819105ce053c12381cb089e11640c780c7146e29942aa8cd718a60fa423b8eaf0e9e3cec3c5878f16ea274c38f847f05b60fca23bd091144d0fa652d8c230bc20fa222cc0c72312005400b809f0032120c01085552316128422185830bc23a243eb8adb03f9113e3db8191029e091c3de80c708b2072c1738a69130a24944cf8965147a29bc8c5818f0aaa120c4719149094a1d3c3a9875508861efc6328c8d217a281c41a85e11d12319c32d829114c219742278c5d173e070402544598c0e303c1f4cf2321fe42f2123c14f03220ebc8e0414f848e1ce43de8191018e0b9c3f281cb08ee1d3c43e818f118e462c04a88e3029e242451c89e3141a3b9c3ec87db10ae1c5c38c85e1146a1764343814703d6425c88a8f9d05720fa20a7c74f018e15ec8c5809508b21f6c8408bcb1dda1f6452e864b029d116666b855516b21e2c38f848319c21162471ca3d14de120c5e5855516ea2982463c7bd0322091c463487d8e9e031c04f9189002a005c00c89852316008424185550f162dd40fe4477848e072c39c87bd0322031c17387bf08ee) (q (ReplayFast.packedGroup 6 0x18240c4859b0972165a0b1c6410c7e027401d819902c61edc01b803b010646fc3b390fb0fea0644075903f0b2e12e43ff87a2837f211403882e91b1d066674485cf0add0646422807105d21e920b4c7b71455058e01d90fb23420f22099c845026503b60288f2481071b74078405386ee014446d403b806e014c2358467007603b40418efd119605a40c88163228a17620c8c01519fa1df42278e8882d300dc029846b08ce00ec04180ed1dfa232c0fb40838f6e00dc029846b01da1ef401d846708ba06643a78083010a097c141820703d2086c570874c8107014c01d80ed01061edc01b846b08ce3bf40b487bd088606420ccc053007603b4041803708ba119c77e81690f7a11ac22187b70322021412f806b094106468968e32810700dc22e84671dfa05a4235808b010503b601d803700a6119c31f86410332038c00a877f0f7e03b47a98d79017e17540ae8071055e366a076ce890b9e3d246cd40838efe021c46590be80771efc0df87b700a606443de8443006e11ac17280ed048608040638a7b08ce020c3a7877d002a063c0b1825f0bb20a442f0858d1e8a0914028845900762002122c537048d020e0df82e500a606440768083048a33f41308e88848b1edc0298443006e11ac0c887bd01da090c1008467031e058c12f85d9052217842c98820810700dc2338fc71ea601c401b846708d6098c64a80150ba6020a0dfc7b700a6110c01b846b05ca06443de80ed0486080423387bf177e06fc123826703ee1c5c751898f071907de260912921a106fe01b805308d61dfc23382e50f6e06443df808f0ac61ef40768243018e006c2d88fc7201201c4028827f2252091415482d7037e07da121cab904850b960c880ed006e014c23386070bb2057454f84c0837f110c1008a7b0886091c32e8c05037e0a1e028900883fb1b1c4ea41918f7e06420dfcea30cf20a1c74f81f90e3227b20c8c053088600dc235863f01da190400a8ab9037e1edc0fe87bd14f6080412382670c3a13e43bf801b177e06441fc838d1d460b9438b8e890b9e453a1c6ca5d122a25544f489b714c227fc80385511dcd0b96221846b0322091c751865d180a0b9487789ed0e3227c2172c44308d63a8c32e8679053607ac8c18b0904ce13e415884990d1207e414382eb05ca086c22c82cf0d2e1a6428284490e3214b45ea89ba85cb119c22e82e505ae09bc89186e0850f276438c89d484cf285c50d913f142506465148191144a1c6451641fd806e18fc0768641002a1dfc40f8f52837f18fc0768641002a2ae400d8053006e1edc3038feb1ea61ef43df8a2b177e11ac2218a7d03221c5c05e81bf13c212fc6a041bf871a28ac53e8e5f058a27840fe847281db066407681699cda04d2076c7b7006e014c23581990f7a119c22e844302d2129420180850f7e097c035820104ce03b40df4267806e014c22e84a5010a1efc0b4840303321ef43db86b4840329b452f8a730e320a1a0dfc46704be0a44063818f08d629ec22182470b1e1d3c133821b00761adc3e681bf0bc20804370c4bf0b2d06fe01d8bbf1b1a2e8c5c38b01044625bc4d381bf13a9080610086e084cf2efc82682cf14ba24544c7895504cd1b86137827105e20e3212fc25f21a11ad6063846b14f6119c22185b11f8e3d14038805112ce091c2c7874f0d6a03043b185e10a6f14dc32e86790fb63a7a35acbbf17a236945df865d063246122c7ce450e2e3a8c4648a60894b05a43db803700a611ac3de845d0886463c00b82890efe129455a4169806e014c0cc846708ba181c67685d90dc205a20fecaef144a07e44e441698332181c2ec8053006e119c0bf8071076a05a20ccc7b700a6110c01b846b08ba1ef40cc86410c7e07f43bf8087217e1c5c14382471d4623d2143ca6d14be269453341f787f228920ccc7b7006e014c3de86410c7e3fac143845d08d6110c515809d010e42fc38b8191944a049e7518a2680a707dc2f086050c0e44c4029411194c22d045344053832207dc08887bd0c0e3a240298243018e2b6c01b819103ee1ef4029801d024e181c0888243018e066435a88488333163c76b85df09d626440cc46b58f6e06440fb87bd14f600dc02981270c0e04441218e89052217843a7877d0d6a005401e818f103921263db819103ee1ef401b8053024e181c08882431d120a442f08261031e058c74388218f7e29ec05284590076200412380bf01ea1f6c3498a6f124a267c50387531e8109861318014848739b42018014824f16c48564053832207dc3de8e89024e090c0638adb03ee06440938243026a1edc3de81110c0e3a2414885e114f609840c780530e9e1ad401e881d8f7e3a1c400c2470f9b1f6c35bcbbf14de24944cf8a61143626fc4f88a0708ee37a41b188488d6b29ec12386950cba14de3ed8a6080a71edc0fb85e10c0e06440888243026a09843de86050ac63a2401b87bf23d2125c0428053050608040f4821b1d0e11663ed82cf937e27c450383631001098600b8985003243b465742438f6e06440fb87bd02223a2414886070bc239b4167840311ba26747198985013e006487c836305fa226c01a8021115e03fc3598cd71596127479683d3197a088c35a84771b221d3c4429044824f06440fb81110f7a181c3028e89006e1edc2d8859904c2031c6398127026b02342758b54824f) (ReplayFast.packedGroup 6 0x2a3c7b080c88343053c01d8169034232240f887bd018e125c4ab8b7913ee00b40b48187029e031c5bc803b1eae177c1e98a29144e28945058781060a287c872824513910686016814f02d2061c5bc87bd040200ec27680c7092e28844ab8a7b144e0f2c4c88a29144a1e0450f84cd048609140238a7d0dfe27820a7c03b02d200b40a7823d03420b6a0a7c7bf029d06863be84eb1536177c546815f0341053e0b482dd0ffa053c2758fab0e29053e0a782dd868e0b747a48a9c868f0fdc0b48b1d150600b401d87bd22f226147ef8019002e027c44d803523ca10043a7876700421acc6708d1d07f219a404e8347074e3aea200ccef050a3e5480143f9805a45e44c28fa908010fde0b4823c879f25b41e4c1e304910e8e501835713d90e3641d8b9f104e0b5c0808f2c8697054c1cd4347917e2afc8818bde858f121c16342e985fa3ef2173c22920990b960f58df485af3234556810111d90b1e3138dfa856300f401c8f96855f1b2c36689ca83fb0abc53681fd14b90abe6b08f1713ad08961128a6d14ba1b1451c4225844a1b0451d403b8f6e00ea122c3cb132207dc2e584c8844b1afc89b403b805a1ef401d8ab901bd00ee3de802d007605a455c80c7044a09141578b45145a20147e742af805a05a401d87bd1572091411280c704be1efc4ba85690cd20ac4537899f124a259450380f10266189c5478267211d0aa61ad835706ba27644f89157137d09fe7cb86930675099e31386b30cc619944118101232a3e5c348820684bf25d453442459496283c1228a45129a261c48682b1148e1efc4fd8ee70322189c569422582d22ae401d822504be2d143df8a2d0ad217dc5128a0b13ee09861828f8684bf08943de8ab9005a00ec3df8bdb048f43cc466422582d200b45218225048b2d145104225805a00ec67c419995be083c03840f18c5623ea01dc1690f7a2ae406382470f7a05a4078803b16f228a201dc02d0f7a07c42b48ab901be05a40788a7b1dea2c9c06382b1011616fc3bf8b790f7e289c505897f144a27dc32e87811b6a0c1457e8a1f03320c3c12183d321ca272401d862b105e22cc112833906a209147fd42258c5619742b485a502021a641128a94807715a477a8b27007506664fb830512fe2c9c2b489e114fa44ec54790631f7503c63ba80f10331091e045808f0efe1cd441b9129204643a41a3424580a21022121cc35040108962258438840f18ac4178a8f114642bc5ef864b187638a20f8c02d03e106664038199058e1e944488cdc84031f7440141f79322415a0f8cb79144106663ba8807100505a601681990c8218fc0b48017219a0054016861d19621ef40f8898523ca43e404f802d22f2005c00a8045115e226c01a803f006e0084078856917ea16148c484431c0e133201bc5690d662fdc2c28aeb07d22f5c5f38dfb158a3a6c32a8103090e05d421b8037044a149a0f8c1690c7e190400b90cd002a07c40108747013907c60b4863f0c8232c43de809f03e2005c8668015008a00fc553807f005a45e430e878317ea462404e840507ee00cc8b686fd06e616ec3f741f18faa00b431f864122f2005c8668015115e226c01a85690c3a3f7c0f8802107463aec1ab82fd22822f9c080809d080a2bec65741f1805a18fc3209179002e433400a88af113600d42b4861d17ce37ec04e8405077a32bc75d9141006f0404243848502062a5435985690cba36d401b8755209907a601c885a82d305a401681998f7a085a0b4c7bf03322ae43de816916f218741588133024f17dc2b48cd717ae37ec5f38ef50ca6195429081268267267c5348925143607a4503403b826637ec24285690d662bf45f38037007507a618281bf8ad21ed43328dfb0ada2f9a0cccab9005a1ef40b48b79056218744868987129a29145258a0f0332291c0c887bf13f50666016816916f2292c3de877f101a0bbc0788b4d0f4906461828cd718a63b9c0c88487191a040c1eb85a9230e0cfa0c8c5ad19b2040c3338d911d2905a60b487bd0f7e187455c84f90562282c0c8890513ee289c2b48be7060a04040818fa51181064630e8dfa82d300b45104163884a3fa457082af030a0f3a099c5f917f22f5a093c193022e10da041d16f146e1b1452d403b958a040c0808a8f10a22e5c06a858907d2115a01bc4850206040488688c10e3a07c433b402d80761d9c01b87b7010600b43048e89108a049c4068198824f00b401d85e121f643aa016c037007646fc0168ae1026500b654e87b7024e00b401d876705ce43ec4c28017006e020c7528cfd1e4604cc40687bf10060f4c1a58b4d200104ce54e8127005a00ec3b382e70139049e01b803b237e049c3048132824f049c016803b168a05a2093c03702c600ec01685d91e461d9c3de8b45157211ac221808b216a46fc2cb81bf02ba021c512918d0e2e049a0b1cab90116160c016c7b7006e00ec04187670c3a18fc3208163101a064465890cd002a005c44d88af005a1824744884503330bd43d2402d80761edc01b808303221d9c3df8fdf1d4a027c8df802d1d7630bc46e835d158a33643d985730aea121c67d8acb152a0f5c6f28cf4805b00ec3df8fdf0f6e00dc0418ea5013e2034016844308d632bc32e86ad1d4619e438b81f9200222d2016c3571d4a027c0168036832300ec4068037237e1d9c17781910f56))) (q (q (ReplayFast.packedGroup 6 0x137478684d2889f112405c8051070a0504074821704b2036c094827312da078c021820d0916416c038444982520144372848f09a215640388445841a0bc44b64403877a02e43cc81bb00a20e140a080e901820d361a683cb058a29042d2801085ab0ef405c8799037601441c2814101d2030430e82d51b2e1b9437c825907970b1432a8d2914950b5605c8799038e091213ec2031752005a122c645005a1922094c38501ca041e0e4827c817302e40948107048a1be412c86f701ea1efc16a412982520e2a05cc12901720e2e0748599185e145457040b9820e091437c8259025203d41c28051017208fc0dd83bd069b0d347cb88f308f2295c6948fcf1a0a196a16acd2b1b3e2f9a12cc02d015d02e6122810702520e14028808d0116071c0da827d01ca2b8403780b9095a12c424b843f04b2146400f8d2d05aa0ecc309425995c203d48ae851b153e100a05ccae1018203d412c80b908b6132c288850722ba0ef41c5425995c21bc437b80f5077a096426589910a2245741c5c2c5069b23cc52042c58ad20e2c2c34259877a007c07a83cb16fa45742014245820e04a41c28051048a023408581c717722e7412c801f130109660948385048a071c13e81070216014419282c4848b0424094838500a2036c12280b904b2133c2458aa702260bac3d642598172116c570410782520e1402886e5084e041c553848f0699041e372838500a22fbc0948107010a123412c442784720bac1394425891e156426643f995c211a4637412987f21b940948108882723cc52944118c3e00da206c5e30813187c19f43f987f200b42d880f5077a100e6e988f314ad0fe62d880f507f20ef4201440599521bc45dc44039a562f6c03d43f985ee1bdc4b6821103d616c409480f5077a0fe437b810887f334ac2b485a900f62bc4843898914d50e2e69485e314ad0d36028825989a2133c2878ae0848b044c096c203046609c2084c38500a238341de832715c2080c096827305ee0bac2088421083e34c45ce813b04b20d3455382450f860424020848b20b509160288385025a09cc20f813b05d638341de8ae1064e080c17b8411084234c45ce8259069a2a9c3df8113003a09146bb8fd0869b29ec07a810b020e06d43e18041005a200c82d874f08f204446948f97019109661c28051025a09cc20f813b05d60c9c1018ae104b22a9c08383f90081096624787790d4d04b61c2832704060e9c57083bd00a20964096838b027609f41a684050f7a08e435086a520b6100c200840d00fe10942ac8817099a145c6c74405870a0c9c1018408825b0e14193825904060eec1dc83a715c2383402881c70826108c698812d20ee109c202808f046e0b4c3e18439805a19144014405824201fc2ac8405099a150455a440587961012213c3bb07720e9c09086a1156904b6028812d084e08e4352807f0ab21342213c34d0492023c1698d330fde125c00e811288130e141dc83a702420eec028813b069a09241698ab4848b0e1420083b9074e383402882f705d6108420f80151a622e742ac84cd048a101628b8d2c88070e14028804120b233ac20f82728803041c0e38cea87f3123482d43f786c60c0c61343478dae1a1219fcbdf0022194c22187ce85cf1bb416ec5af18e50b6e07583830b6606140a242d78ad62962163c7b306120c1c2d580f111810ac64a8898b1f450aa62b88fae853f3bec3458213041634b4285807084ff086c3534267a1a603c212fc19503260ce2123c3e110e1090e36c915684831ccc6a987a4840f084c34341af80321e4a0d0c1530e4d06464d68b3313bd05a64e48365135d053e8088ccd0f15024638f8090826b15a41ab8c8f117e36d416380f1156504ce0e38cc6805b1edc01640c99496291c6118a428077285c5098a1b22d2308a016c02d029e00ec3de80de818f1cf42c2403b829e00ec0b480c70efa13ac1318715026a006c14740c78f7e00b40a780c903220684099816900761ef40d787bd018e25d2100cc530c021f6a099c16900761ef4063802d035e097c3348a07130a3e440f382a904021d3c41b8132840329bc16386b31436281c1828925133e338410090708267031c12f8a6f058e1acc0c78a1b140e0c144b28925133e19a43aa827f02662a3c07a80ff0b4a099c4df8699038e2b540dc842722c9080653786b319c20b1c5038a1b12ca24944cf83d518d2081c09941af921a261c4a68a4b141e27ec8bc8a45031e0fec0f38a7f148e3b9c0d7875322ed06be1828d1d19c2257c16b8aad04520f54080833e83430644064814f0f7a00b40b480c7144225d451641918f7e00b40a7803b0f7a06840d787bd005a03240b4814f0342079c0c88bdb040108f632e8c23053d0806016814f0192091a0f8c75505cd079e4068c62832300ec016890d130e25345258a0f13f645e45228a43060a063c356865d0f6a335c0f386990d2e168c2cf874f067e3b2c1ea880d0322291a0f3c5750ae608a41138a9512be23043138f4310ca1a540e185250cb106865138a210ad227dc51280f31415061e0f38240819303243be8169029e2de427582010f7e139a064c7bf02d2053c0d08777018e03242028a791c862efc53e81eb088903265bc818703421ddc53d814f03e20ac43a789f7164e15a40788a0b060a25fc5148a27144a0b1c68e8ce1209a08a456a865d1b6a) (ReplayFast.packedGroup 6 0x3a241dd82451a2d14de8c4903d1b79149e03f8019002e005401f8523099e3aec1be88150fa6409c3dc87bb1fbe46742d788dd042e1004652452580fe006400b8015007e148c40a87b9013e22d43dd8fdf0d7a120c1118b3d0d3632bc3a78a908a471bd458844cfa04e133c6658dbd0a4618cc8c480170032005449d8bf50f72027a291c4cf199636f400b8019002a24ec8ce8e2111b9133e45a801700320054022803f0f72027c29191890de616bc26782e708862f8c46a45238f763f7c40a8483211a23741c485b30fa625e43738cae89cf1b9c5b144cb9c66409c3f683d30886005c00c8015008a22bc44d803500fe132c353809f0f86120c5ca8cdb01622d4c88984a30aea067c45a804910b5132e883867d1295132636b86a68983022404280870f82027c7318fd2897f194c32a88d9151e154c42f887f1b7e135c2e2406b80d60a146be44af86521f143f280150032005c022807f0f8609143538357048e1aa431482fd002a005c00c88af113600d43f48d4b095e126436e86e5004222d43ab81f9151e0c6c5cb8e9b1cae1ed42a78f7b0cf215cc38d8454895f0d5c17e86290fd2352c1238015002e006401a9189097e1b7c257802112621d5c2aa84f7224a19646de82a9086d12fe7cf88b489731ebc00c8015002e0d5c19487e50f8a1f0c3a7804500fe1a9c12382fd1a9600d465786d30dae00848c487570aaa18a427b8659158a10da258c019002e00546729118895f005c00c8015095e12c4457889b006a33543ed85fb0bfa2a3c7998ab0895f1d6489084ae89631d6c7cc84af813e06bc00a8019002e011403f8bcd0e9e1a9c36e86df231222d48848bcd16320b043148015002e0064457889b006a33547998e0119ae3b8474b8db119190f261e48274895b040456a869b0d321d5471744ab949a17dc53b443d9e9206343458515087a2a9403844a59e921a2a250c8150b660e248ce87b90fa6008c51f8a6b0dce276c241897914c5125e0c588a6891b00b4245c7bf13f911ce4c5802d1345116e314861f08b3282401689fc889f179c51644499b1229da222cf3f140d10fe3198dfa884b434c0168400880b44d45054403947a114453044018ad233fa1e5c5b321590bce38d904a85ab17a45e9424394ba29944cb895d1542294a10ccd2914ae178c52541f79e923fe20dac9f513be0f9c4d641b3836a0912094c82f115615a45f385a710b600242444109a2c2454a06dc071163e33ca05cc051070a109c17b906112da01fc155805100860bdc1c2906112da08d405c81c700e2086406d9059091a117c2668109026606cc0c4813a82131e741a340db870a036420040b980da01bc2af821908d21d0c35184cc80870e1402880b907960424372842717de0b54038812905ee41844b681f700fe071c09d80db0086123482c41f78abe10943b785170f4d04a609485b107960b5403880b9021201441c286e5084e090c06d8401002a0fe4675848f084a07dc28b841f04e60e9c090871100a204243728385084e090c06d84010ef20052121c3bd07960b540388109070a01443728bef084e100c637842505e6123412144038dca11a422d808904850bce1de83cb05aa01c4084838500a21b945f7842718de10941798243810a090c752802d0e9e0f3e5e6902685e704a402881090dca16c463781f704110b5608486e5088904261de81088563138c386423d87ea0d3a084c051070a08f40608405025216d405c85b1004e33ac0dd81090d521bdc12c82b11496295c162c5e316e10ac669486550cb6367c29187bf1b9e187c4fe8a5114a618ac0f882b084fb1c646924243926223540108d51184508f61c28d71017201441c28243037604ec06d81290b6209f423c823d058a34ac2b4898d0b0e1fe42fb864d14c229dc7db807b178a2ce2162c3cb070a0bdc37b8947008625b400f9058847b090c0dd81290b6200b43df823d05ee1bdc16a423d847a0b14525423d9a520b145218a45021e08f4507427d848604a42d8827d005a0b140088a4085ab0b541a6427d8b6216d41c283cf043609f417b894684fb34ac2b485870c9a37ea121c1290b6216d41c2805104fa11e425a84af05e6101412182f7128e086c1e787bf101a32fc1a643cf879e29244058a72879f0f3c5218cc914890f3e2b483cf0b0e312c3568c92879f161c6258b3d1925090e121802d1a5615a42c38dfb0bee422a179c12904fa12ac25a847915020c942da85b1070a0144138896d04360bdc1218a7b005a263459e8c4a84fb09f4378915684fb04a417985b10b6a014413e42f3825216c42da82f302110f2e05c838501ca0724675427d85e609f417982d905ee090c53d802d1a5615a44c685890886161c26687f90bee151c7db878e869b0e1402883cf04e50bce12c824285ab02e4028838502760bac13ec32512d9010e1c2805105e6010c038424387960b146dc4043870a014417b855f128e133422d8042825302e41c28051028204a43cc80c101d206ec1de840304fa090c1a6821704b20b52121c27d080602e43cc81c700a20e140a080e90dca090c213801912f90b5680484cf0fde143c179807084fb02e402883850282036c16a8799038e100c13e83bd037603a40608129008a123421f834d042e09642eb89952011100e22482d500a20e1405c814101d204a4201821704b2113c17880710ab2)) (q (ReplayFast.packedGroup 6 0x22d400c8017002a231458c83d300620f6475d9119126501ae01988b50032005c00a809d077a3aec25f806b0fca1fa430e83b5224a367a035c74f00660bd471980150032005c04e83bd1d761f9401f809f0f823f7c17e88b1048a23140359125095e36f42b884b90f6902be1f48584807f027400b8019002a00fc49880af075a2312057c033002a006400b803f12620ef419e403f807e409c01988b505ea38cc00c8017002a02bc46284c11bde12c449940af807e409c58c801700320054057893b05ea38cc01988b5007e409c457889b154e01fc1e980cd0fd21d740d789332232412475d88dd234e034409e8be70ad21a348bf8dfa835f00fc81380cd0fd21d7400b8019002a02bc49d88af11362f9c19881be819b005c00c801505ea38cc01988b5007e409c457889b006a1f9c066852703460e4c00c8017002a22bc01a83e3113218ec03e40cd85ea38cc01988b50d7600fc8138edd07a60334450801700320054057893b113600d4553807f223a08841ef869712661ebc33191192092209c75d88dd234e032c55f8ebf0b1217fc0248456819b005c00c8015015e24ec17a8e33006622d435d803f204e22bc44d8035154e01fc0668ebb06c240b42608393035e14943f481a30a6e08841ef82b50d2e24cc12887af209207d446e883b0bfe2e4229bc89518ca0f8c11184388a4b00fc813801700320054057893b035e22bc01a875b0eba1f9c632819f17cd130675d8033116a006400b8015097f00c446240cd807e409c00b8019002a22bc01a80cd007e409c01988b505ea38cc35d8019002e0054457803507a644647ef822307be0f8421c8c64835f00fc8138019002e00544578035019b1fac3f68b2f0eba18bc63240af8032005c00a80af019a0bf42a040cd85ea38cc01988b5007e409c057835b019a006400b8015115e226c01a87b521ca0f7c0d7443996a61d6c295869a835f3e348d48e1118c902be06682f51c6600cc45a86bb007e409c3478019002e0054457889b006a2a9c03f8933035e384421c83eb2092446446e8ebb203e12fc3da865d195e13048c4903d0906012446184a3015e377225fc7b106020c0c413884718ca1d7434b44398032005400b8933007e409c2588019002a005c4628033067b22d401f890a835f033401f9027090a33c2066c5750ae60bd401f90270d1e0cf46018b530fda06bc3e183d305ea38cc01988b50f5e00fc8138019002e0054457889b22323aec2b880cd0062230c8c491d311890cf617a8e33006622d435d803f204e006400b8015115e226c31e87af1c22167c8b940cd8d76120c66d8699033e211a01fc02d1b7a15c400c8017002a00fc46a865d0f6a43e42a8809c807f006400b8015019a24c401f83bd013900fe00b8019002a00fc49d802d1b7a15ac01985e30b0a110c06689310e6a0c2434584ef00de0852184c7351975033600b8019002a00fc49d802d1f8a36f201fc02d1b7a1f9401988b505ea38cc00c8017002a22bc44d8035007e2614066839321f20c2404e880d0042354400888f30ae22bd429381030c3e12143aa84be819b006400b8015019a006400a8017118a0bd4719802d1b7a00cc45a88af113600d4199c35b044636741ea83d7060a2bd48d58d1086130bd4719802d1b7a00cc45a86bb0032005c00a88af113600d487c835b0446149401085710a4e1d3c3aa843907a6439419e87b1060e0c2465a83328a4f088c1ad86bb0d2e1ec419d8337033e198c34d8edd18d203fc08088c1155a3bcc75f4525805a00cc00c80170e5a1d9c4a5870f1ade1c3434584ef0a0e08541d3905c807f3fac04e4033813a006400b8015007e149c01990270a6e2dbc7ef403f85ea38cc00c8017002a3aec01f83570a6e24ca01fcebb0066409c00c8017002a149446185371fbe00fc5b788c507520eb47f4898516661f6449d87171d1213948e085dd0c3a0e843f4874f0e2100fe75d85371fbe0bf400a8017003200fc553807f11ba0e1418b831903d60304135841f027514de01990270032005c00a8ce52225149601990270032005c00a80350c462c543f483d30582444c7ef82fd1f1a35b446282a911fe188c2f3841199ae093c21b86548067005c00c8015007e2a9c03f802d006636f47ef84110d5214940d782f704e60e1429b441188220f3a2a8c019002e00543238541860a3aec293c3a711891046208852723122a9c03f80331fbe00b46de8537154e00b46de8019002e005401f8799070a04ec2d880c11b6624ea208c52723122a9c03f80331fbe0bd47198019002e00542a888dd00863aec32383571082006400b80150a4e46240218ebb0c8e0724553807f00663f7c17a8e33115e226c01a854111aa41dc208893b0dee04d40f880208aa33f7c01682a91b791506553807f00663f7c0168dbd0de2104429bc2a911b910463478aa700fe00cc7ef802d1b7a0bd47198019002e0054457889b006a0d340e4907705ee24ec01085e30821149e0168c791b79149617a8e330d660f3a256caf50d6615c45ca848318be18d425644cf8dbe241a1e7c7bd013d0bd63db8017002a006417a8021204e1ee404f8751079d0bd604e87b700fe006400b8015007e148c45a87bb1fbe1ee417a86f30dce462446a809f0d52088c59f42f580fe006400b8015007e148c2678ebb0f72027c81385272312149417a8537042e) (ReplayFast.packedGroup 6 0xb5e5df82d70d6a325a16bc1d70de61b6c37a868913a228d452d89ff211a26da0a4c6c10f6e075c36d87bb02921ad434686f3101e1a8c6cf86bd0fc6178416b829f1592278a351c6c10f761a8a360c3bd02911af63a28b0e8d6f2b64386414983ae1bcc50f86b70d7a0ecc0eb86db0f7627dc513814914151af63448a248d6f075c36d8a2703ae1bd43448a25139227842288be28d6b1eec0eb86f30db61bd434686a58f5e15c451989cf13fa39bc52846918ae227f2153c57114b10a7e350880f09ea1a84407829f0bc2375a14fc80f0d12075c36d86f30d461edc35083ad0d221bd4153829f1bad1a461d486910d37420c51f469187b21a6a1d4cd4914990a9e17e82a7139a378c52242a785fa19b214fc68903ae1bd436d86f30d1a1a8c3db86a1075a1784397880f054e0a7c288869107520f64352835313962e2c4e946a585fa075c37986f500ae1b6c19c8b9b17ae03d40608e99071204ec20f81c70b9e42da351c6a10d1227a469389ff206e1a240eb86db14b61bd44e8835304460cdc1ec83ad14251a860eb86f3143e1a2451281d70db6289c4fb81d70dea1a34241865d18ba273c64d89c283af1cbc0eb40bf817e021234dc9df14263f6450a419193ea0644507469388f209fa1d4c9e5148a290c60889cc85af2dec50042a7942a28345c58a0e821b287417f89f280830434020428185ae29320ebc7b7101e1f8c2f0868903ae01bc140860b0c1e144420087a3054e0ef416483a90ade298c7ff8a4c87531eec3db83bd076610143a7880f0fc6182c1d4455198c20c9a153c80f08021edc6cf87bb0bc21a2415383ad05ee1544348ca63149a446c8ce90ba8aa31eec5df87b90aa227ac5228e9314b6264c4ac89d306a6031c5eb45518f7615444f489d1142627fc1a98d928aa31eec5df8c96854f06341648551078d075e40787e3031a01c477e8b0f1fca0a9c0eb46158c6629420ebc80f0f4a1d3c3dd87b7080a3bfc34686151b3e16bc3e987f103ad1a363dc880f0f3e085a344c6e7101e011233ec6e9208519de6d28677138e1efc45846778cee273c6d483ad160e276233bc677005a36a445889c71fd20eb44ec87d909ca1c5c6b346779b52270c016905f13b2276c49a86770c0a362c4e646779b5200b44588fe9138d060628c81808c37195430d86528ccf36ec314802d13e519260728eb6836f06dc122429f9bfa1f8a007c3b30e6a327c007818d053d191e3a78d7c8c8b12a483946418a86091231fcad90c771454184461386ee40ea300c36306aa39ea2e9ca771a4a29622e7c7690ed600522e5cad90b8b14542ddcc610d1516965ae80d106c619cc18f45a394c629ac60889da8a1b1c3c38a850d09dd164e28a859887fb0ff47d8458f81ce06342cb458d9fca203c3078f288b0716cc1c180e9028115be2b789f30b06293437c85af1d0a25ca2c1c57b199615ec2b789f314b2178c51788111a621f2a2b7c6f907023a143dc8d310f761f4c4e08a090b5e15b621282171b3e2b122a8cccb0aa21f8430945518ada1544728456d8ade15b42a88ccb0c2617843dc85831a62287c2c68f6717ea296a2c6c6ef0089160e2b7856d0aa23d6c4d7456f8aa228822b6c7b70aa228bc66585510c46288a2a8cccb075a184a1d4cd9f0fe1060679c83a9030201c2070c0e1010915063178fa28a6f1d741ed87ea8a67198c705443388d610ca298c47115120212292cefb0a0f1a1c342821308da01c2265cfdd12290fbe1f7801485eb280c1ae89ba810f2b8439d8ae10a2e14645d08c6f0a1a0de438b83a705ea08d4101832709961ef488f87c1010d132e36f82f704d90bd61d38ae10a2e31bc28c850d06f2021410484cb01d20c9402a87c105ea1b7c7bb42f58e2e1ef488f80878fb224944cf896514de29845038a5714ee3ecc5a882f4810b0214043408981fe31b2043c089010e0052267c6331ad9132e5708f490a2e166a137c26f0e2e1cbc25f44c18e623fa2137c26f0dbe1d948008a2e84df3b3c53b8819169a09ba25fc7d914ed09be137821b05ee1d9436f87a709721f045048a750e1a14c476180b913820d7407f833b060a12ce7f48a1c84df0bdc3b286df0f4e12e426785330ac21c3c25984a920c209bc71f8379128512e63b287310f4e141c38644b182b217721e4c6f50b661eec02a83c904e512be38c83ad14ed0f3e52485ed14a90cf63b8876f00290bd666a85710c662c54636809d17922a3a132ca430d7e291a110cd6d0b4237820dfce89185d06be0f98316827b28bc0168a22819b208c72584290b11027e7448d12813b1fa416087ec80d71bc45a440458e6a1f8c342851516d900fe51c89bb1a62275201ac5170b2900ce2ca85970a2e185a00cc56b0b0d005600a9027007e0f3a00acbcd007e027c01988b505ea38cc09e836100d6261400b8019002a0114457889b006a01fc3a786a70f821aa47ef824705fa352c0d7809d1f163ccc0fc826506362ac45cf883b1d362a3c4298f730a5a153c66c80d6813b00cc09e830f0e9e00fc04f80170032005402280cd05ea38cc03f87c11fbe06bc3f683d319de253c45a836105fa352c35386a9013a1f9465784b909923ef48c4893b09960f0c34541af85ea38cc01988b506c20bf46a582470032005c00a88af113600d43f3852f12f62a3c08085a10f6a395c25c413d9d7602741d380cd8066)))) (q (q (ReplayFast.packedGroup 6 0x39f406e474d8aaa29ba39ed18322191cee7078dfa8e131ec48d44497805a125a0f8c76b1c9105ae016916682cf46c48c541618eca35fa071c6ab03e10216071808482b7056c042415582aa0212089c1610109036606c808481bb037404240ed82ce021205dc0bb010902960528084803b00740b5401b8036044a01bc735067e163c3968037137e295c2b884c7158a43c201bc7350e5a29bc2ab8a7314d20cfc52b8efb0b1e1c2439d81c9006e15c4534899f124a004457a88f31966121407a8ad501d900de4cf8965124a292c10c803681db1acc4cf8965124a039c2d8846b01da3c9409f859d13b2011c1a885e10a4e09543c486528e771cd451647098e6a281c39a872d067e1efc26346ff80a22a2a360c6350d6b040c5f3458f8c3e295a2abc72d0e6a0cfc3db84c70e2e3494298ca530b1e2962209c2a9135d0b7637782dc804300844dd43c38f7614c43db8557067e1cb41e18413219d163e6538a508a631edc2984583944615ac510457d972a28ca1cfc39f1c4616a45ca80ff1361155e3db85210a630cfc3968a2f144618cc833452187763bea263ca6f14ee29a46418a5688c341a452244139b3e3d5219fc33f0f821cd4016872d169a44f219fcb4d005a1cd419f8412887f466c53b4413a182286a144c0f50f3105760ae8084802f0a2400b43cb9ada431a1c4cdfb14950a26144877a867f2d3419f43838e122fac1d2433f8e6a1cdc7f48a2c84af15a4595424384860ef44f6424385fe0cfa0b7c5cd02de135a106c7af0fae15f433a41a78c3e0834843402f834e16c48498a47093204540178a0301e2090c0168a530c3e178c5d2801117ae195427e85210aae05d40e1886f1171090e0178a03070629c48438d6d067d08ee6fd8bdf0caa194c57581c30a4221944528488805f069c2d88a47071203d41c190930486010c4f687bf14e2421c6728dfb005e08ec5328257067f0eb450b4257a1623712121c373034e16c4523838901ea0e0c12b833f04850e265788413005a29c2121c7c104861efc5388ce5069e2a7c4914243948e1efc5388243153e47641de90a8867f095c1b98383034e0e242d88a4700421b5c12c84c714a6104c30f85e301ea2f5c32a80c11ef1095e1b98383034e16c452381c9077a0f2c12b8a530826131c2f180f5204a2f5a12bc16d087e27541948383034e16c4523802114da04544cb895d123a27b41e5836114a6104c30f85e3174a0cfc0088bdf157e195427e80470a422bac741819304ae094c159885a887f27540108a6d0d763be21e5c02d075a42a21c4c0db00de2c3a1c1c1a70b620e0c01686c08707069c2d88a6f148e29c48438127813a049a16dc35b0a4e382462e81030f5e1ec48d48e611a9631920d3c0210b6e00fc0d382db14e22dbc19482db210e29c42bd802114da285c1d389ed05fa091c0108a6d022a265c4ae914d013a3a6c1c1817917f10e0e06b884f10a632344348e7685b700b45298feb160e29ba0d3c7c1140500fe51c9081004229b45328115132e257448e8c7914a600b453890870d722e5476485ad0f5e15d45a986991632027456a819f10b500863db87b90042085c5298a47007e28e45328a71090610fa010ca290f72299401f8a39004231e45294021834e16cc010846d05b601c477d8381855637d216dc0e70c12165a0d3c03f05b6015c1e587bb0b66069c0608380834f0b6c3dd803f00ae0f2c2d981a707031ad47da41a781ce1eec0d382db0712280c4ea89ed1df61a2c0f58aec85b716cc2ca896307121bbc56d90150d0908360168a52834f16cc0748599007e1eec09581a701d216cc5e18381041a0214230858f00e1069e2d9801b003a0f2c5e0900f04221454298412b81d20e0c02b82db034e1e6c236812b064d069e2c183830b66307c0d383cb02250d060748340871328a4010cf1114de1ee45328a5d0cba00fc51c86af0b661eec5b48a030e9e0e241e585950b3200840748fd913d900862f0857114a63a248f48021183a39121c4cedb1a9a3e84386403f9cf228a41c48a530f72085c7e382e714ba1b844f68a650cba15ec2da8499022a265c4ae891d05fa1ed437e89d5007e1be44088a6f19ae15cc2ba8f330dfe1cec8f8883a8e7727b408a885301ae0c7237fc1eb03e625b441382f1234a20ea37ec2fd0cba0d4c3588c128dc30ee40df438994520e243dc8a650f76280c37082fd0dfa34d464c8a5c8dfb28a44088a6f0dfe297437682e70df91bfe3dc8a650cba1eec50186e105fa37b237ec975148d1b8651487b714e218cc3dd8a030f7229944f68d6d074e426a006c00d1a1d1b6e1da8ab719a21f8a03cc07700f21d7a360ca4714a63f1453746b5871228a2351c0e91ed51a8637a83870046205417b85af0792023c661438187022a1a346c18905560c941e346899f923f822c6c75918750b5e59689c0853f1df43bf801483af07ac72141498f760b5c0a4829f03ad052616b814914410b5e2c6814903ae1bcc37a868916360b5a2c6c14903ae1b6c5228b1b0292075c36d8a45053f0a7c37986f500ae1a243cd86a0853f16340eb86db101e0a7c0a48ff11489163614f880f1fe205240eb86f30dea1a2416bca43146227344fd865d1cdd0a7e0a481d70db61bd414f858d139a29144fd89b313ca449c1af82fd17590a7e35a868d03ae1b6c16b89eb14020a7c30a87b714d5) (q (ReplayFast.packedGroup 6 0x3972244c4570a3e1222280c02d1996181c280452f804628ba280cc3914ed13ee3ea8448897f004c00a42978126276c1b08a74837b28241ad89da832f1b7c12c405b8a9a1884329404f85aa03e439e400d94ea29c435f8449145e2a8c33a804f032e15542a6800d097e22fc1878a3f0886293414b85bf00b6268c4b48d9f00222bac32a86b108aa06f46d38e04852f296430391110eda16c430e8bd3138100365388555147e05b402d8443125225a432585e90bf229645268f8922220ef42d889f318ae305c0f98aeb014a00320cbc05914ea29c435f8aa3134625a43c8878b056e065c0bb8659077a27cc0fc82df110a18ac29741978d7e1e2c3c882b700b2268c4b4865b0ca606f4808807d11120b7c7bd84be809f29c453a86bf0cea28bc4d18969009e0174278850109f637a41f4865b0f2240440cb82b700fa222416f8f7b15c227ca027ca7514e21afc33a8aa303d6112451789a3125225a437681f903e607ec4ed8297173e20ec2aa8835009e193c52688d31c3a243a327c555147e24a44d1883b1142110c35f857b08aa10a440a80c10c9e270441985b105e233442ca4833870a01444b6826b0dca086c59e8a6a8c9f0d8c32748159f12004452c464f824a193c57546ed889228bc25fc3bd13e5112670d84488967340c538444994c612fc22486ed0e2e12cc5a447ab960e29da376c4bf14ee1124531871720fe110c34284b38dda15b21acc3591be9112625f8a7714c61c5c2b68df5089212ac3ed444994ee12fc5388a75147e15b45318a2f0892441c2aa86cb0886129c390871f0e2e268c494846d09661eac86f8832896707ac02489db1e7627cc1b18aef09651eae517804b04961eac7f490ce8f570eec292444994ea28fc2aa86cb14c629dc390871f0e2e268c49488e50bc2112425585f70bfa20ec342868b0b36228412c87cf03d6353c3e089db141201247ce89c101d227ca379c2bb048a175a376c6d704b11ac6244851f08a9168e3308fe6887b1cd40228e2b0fc610f43788b80833b20b441d8863104e10ac0ce456d88922392258c18d031212c427680be895f007c29e44a185560f0e0c4807086b30814107807102ba4342183c62314a50a06051808f1dc504ae721873518c21a14771846908be023c051853c812704ac04986ed05023a1402242818256024c1738ccb0256024c1738a4d0dda0c1c34284ab08860a042c2430781261ee41e142a788d638fa049ca2f01260a9c7888a76854f04ac15389f3012616bc1638a710f7229ac4ed891f14c50b1e379881512e5024e3dc8a63054e27cc095809314ee433c517814914e21ee415389f314c612bc2d14093842e296413e8a71149a085c5178281233a024c4e042a78f7228bc53589db054e088c75942a78256298c535865d06b246741de8a7113b61ac434c904d0eaa3acc32e8a77233a29c438c82a7134624a4183832b058d0a9e82a87b5149a1b841534307934624a467d865d094203c408088c1060e1ed21acc37d14c629ac4ed812b134624a44e087bb14120d6407f82230ada16bc7d38a710943038c3d5437584fa2962095c9db025627041ba8a3e892f3c44517412b8f76282444a812b094228ba095c12b145d11d623a849682571eec5048895025627cc4ed83531e2229dc51f8a710aaa1b3c17e85b30f7229ac84483c3090634842cc8acf0d15225651f87b9112329ac10b8c7914b121f645880de842703a410943758f7229ac3dd8a0906ea1ebc737453d8e1e1c4c29e84ee81fb03f407c8a928923023c248444f889e288a438c571172921be7db8a6890b71d9438748579c623cda424c7c1007d1a0676b868084270c9c1098b24852f1e2c3c88297056e2aba423c61f0c5204f2420c02d145d208606b800719bd0f167fb8821078a2c7a410c84110420c9434548418b3620862368efc903b1c7455145498c4217942a4865280cb01bc3a48064902f17cc41d44d98eaa136231ac5710c6a03f42d446a386fe1a8a15fc699057e1a52408c21b0a45203e2d78fa690171eec08f86f50255201606e8140900317cc3ed47ff8ad611447b745398a7e14e42eb433d867a1e9a3fec63d20651fc636e855d0f451f765cf82f303f619ea3e9c4510d8a1ebc33c8b9903f207ec0f98e1d10622e7c28284ff0b16129c068804a8f9f1b6412c47cd83e619e23d6c6df05ee1e7e60c87a68ce319c47c0479d97ae161455f8f5e8e03067c3f640df8f72037c380479b83d6139a0dac5e31909037e3dd8a15036a271c4fa8a0b01be26b43ce82e7211a283206fc0df0f39047e2d9811e836b06d41c38a0a836b06d43cd8815141506d63ce82e70f761bbc50a87d30f6e3d442d98055036a282c10d91b70a46285a3cec7b70f3907de0fb8c9e8f3b1c0450e909d0f761e74506879f138e16bc31489f5142a284c6ba8fa706fa1bf44ef47ab858e0cea3cfc5af0046282a3ceca1d142a427450986af0cba2da43a7862909061eec4fa87011aea1a8462e89c68e0346bc10b8a110f6e287450783290bc6188c7aa81492301037e50a87c50f361b9c8ce811f0f6e28342d980df1b3e1c023cdca17142a1edc8db479998f228322a7c1f30a9e3cc23c9c98317f91e2630391748a5f14bc15b8c8c8f033d948908ab28eff09f450b477d8606032c18d454f8f5e1ecc2a7477b93fe1afc50141558082055405f47638b2e) (ReplayFast.packedGroup 6 0xbfc18e87d9052a0e6c0548ec703361f6c0bc8aef01560d8c06b884f10ba2c1c0a940ab85fe0c743ec8295073602a476387db02f22bbc0f8809b14ea29241ec80ab01ae2144446803106d102ae0ec87d90e2e053404d8c7505fe3b1c0f88a7514560f6450283db063a0a541cd80a9028e066c05580c115de0d4404b811506be01544eb84b30dd61f04102868511b6299c23287b50cca198c30080bf0a3a010400a40ab829a0bfc18e87db02f217843ec871703b2030457781730136025c2bf80ab04ee0a54763839b033617040a9886110a6035c08a836306be292452a89d7032e3a3c5a485bc84ef19a40bc8505004e3a320a6c2ff063a1f6c0bc87d90a0a009c57781f10136025c0a6857f015609dc06b836306aa258453a8a5f140a3ccc3e08a6705720e647088df0857320b443185e1028e17040a98a55031e17647ac824484ef1f6c3ec850503e2025c17f884f10aa21744168f33052a3b1c531839b07ba17040a9414d85fe0c743ed81790fb214140138aef0136025c3da814d06c6030c4b08a5f1ee647b20a6c2ff0f6a1f6418e87db02f214140138aef02e607c404d8097061e09dc52f895514c63a3488282951d8e1f041cd8a5b0152199433188291056218c42a8883029a3f1406b42778fb605e43ec8505004e025c17f8f331e6220b441f886310aa220c41087270bda18820ecc17315de026c536836313760d5c50182ff063a1f543ed85e101821fe42cb85b1109105ce0f8809b012e0bfc3ec87db18a614141e7857b02e617cc0ec8aef063a009c558882d107e2154441882106c6258453a8f990d922c520ecc17303e2314c3ed87d90a0a025c2f98029107e220c15c85c110ea0bfc18787b511d607620b9c1f1061e23ac13b834b0fb21c643ed8c5302e509de1c9830f013607c43ec87170e321f6c2f083cf0af61414629809705fe248452a8a5f219601ac3e7868705ca07ac747831d02f220b441f8855110609dc41043cf812e026c327892103e22924100884b10ba40b453a83cf0fb61f6417f80310c960c742bf80cb0c421ed40a683988c9f0f3c0f887d90e32314c3ed834b0c9e293401881738c9605cc88a82b903aa3efc440464b80521f6438c87db0a0a314c04b82ff105a20fc05e886310ea220c3da81ff057202d4325464f869600a43ec87190fb61414629809705fe40b4100883f10ba212c43a82b90c420c641b081ff000e192e0ea91548c4340b43ed87d905fe15fc06587b502a6066c310434b83e21f6c3ec850518a6025c17f830f15de0c741b1802702f220b441f883b10c6215444188210afe032c3da8621029a25a486187c11f1e29aa0a6c3db07ba05341a546219686425c310814c879f026c0f887db0fb21414629809705fe16fc7e285f3079e2934486894d105a20fc41d8855110600c41638aef063a0d8c41042c78fb617cc3ec8505012e0bfc163864a85270a4c5a142b985fe0e6488a82b90525192e05e87b48c0325844908a928b731bac800454d8a763b8c34544b38dd60bdc1b8827488e303042bd8913015611ac2cb80d704ef04542de41f1805a2c1c66b809b0fb636640f88d5d0faa0864259847112221f6c3ec85050e2e025c17f8aef0632410414d80ab08da11945cf853d10ba09da259c1f1005a1f6c6ae8b0719ae244404d8d990faa08642bd87d90a0a025c17f87b508e22bbc18c904110ae02f4221846b107e20ec7468a331106214c36785551c7a2082238c35709190b1e2e08e1503aa44520f8c02d0faa07c43ed82c7101a113a163c02d03e2026c5838a550fb21d9c3ed8d290bc21c5c17f870d058e0f4c7348b42858f00b440187bf0a7627f47718357122507c63ec871908e1026e3db809a817b0a6c43981d88137026c05e8ec081371ee40f880bd005a298c2808393042e026c2ca87d91d8a1c6476d8a71058e28ba04dc1f1017a298c25985b31382026c04941f1817a07c42a687b90b71026e3008aef03d6026c51745b9805a085c2d989c10aae37d43dd81eb14120d54577454d817a1edc7604471960e294a0f8c0bd0faa0bfc3db80930dde1f643ed87170bc21a1c0f5831d0182165c25540bd8b7202f43cd85b9017a153457782ff063a009c33487db0fb2141466b8b070f0615ec3f280971d1a0a44763829507ba0f641cd81470152054c430885301ae0d7c6db86e721a21eec4fb8839138902f63ed87d90a0a335c2dc8783012e0bfc05e89151d1a3b1c1ec8dca817b1f643ed850519ae2c1c2dc854d012e3ccc05e8911144620fc416888310aa07c40f581f90136273a0f8c57b05fe2bbc18e882106aa36da05ec7d90fb6178438b85b90a9a0bfc1c9818b0c960c74060859b0b2e02f42d784711db607c487f806d00de1bcc69782bb0a8640d4147909e8c971f643ed85e10a9a3ccc2828cd7012e0bfc0f5802903f207cc41f88830e4e051c2ec861d1ada1eec4fb809b138916e604b87d90fb614142dc8d031e66008448e8b070bfa20fc41687bb1106218c5018ce307b20d545a18aef1e560a4c310c07702a516e63dc87e50fb617843ec87170a9a0bfc1c98b070c4201d4377853105ca166c236846506b21a1c6b58d690b7118863f28a5b1e961eec621454d9996374a28fc4010f69026e01186f5070e0bdc2d985af17b1025e5838473012e026c314865885cb0304172831c83b319bc0ec442d885a))) (q (q (ReplayFast.packedGroup 6 0x1ee410b833f1bea02ec744818b1eea1bcc2728071036e03ac10582dd02ba06cc86841b78f72085c04f833f01763a247ba86f309ca062c6fa835900e21edc10a887d2382057c0db8c448177027c19f8380813f02ec1318733154a02ec04f85cf0e9e1edc003870b053a05945f983a4853b027c3a780330f6e001c54c80de84c702ec04f85cf0f72085c74482bb09ca0f0c1c142079ada037a04fc0bb0f72085c04a82071d12098c37985d70e1a027c1e7838e84c702ec103906f0f72085c74480330f6e001c04a80df07b23b6c1c1903f01ce2c5c3ef42078e660a8c3878c19053a1ea43e387a6812b1ee410b80951ade207c837815f0bba06241c140bb8f721edc0038033040e0d1405d8b6f213902ee3dc82170f6e3fa403784e51a5e400c0b586f31ad614fc28b8add0b362a5c05d42078f6e001c31487b9042e00cc3028b6f01be3fa483340338f7600cc5038207193a27da103c7bb0f6e001c4fe8633040e00cc50381490f723d52103c7bb0066281c1d689f680671eec1c587b7000e34e4131870f0e1a139401982a100e100ce3dd83990792280c131870d09da1c3c019834b040e037a1c1c59b0b2e16bc76d434b812a0a340d980e105b9098e01987bb07320f2450187b7000e116c42286090de61c1c10380df02be0e0a103c7bb0f6e0f2450183990f7227dc35083bb116100ce3dd83990792280c103876906964404748826309d61cc430485dd0bae185c0af80330b360e3c2d783cf803e3e821a5c7bb0792280c3b489fd0bce0d2c60e870c86971eec4fe85e70d22116c164c4d50b85081e3dd83c914060e643db80071d261ee417389f90aae081c8808410840f1ee43dd85570792280c1cc82e713f21b9c74987b7000e2e14208834b1ea20f3c10380eb0c120eec16487c90b2d0d2e3dd83990792280c2738b4b0f760e641e48a031556119423687b90aae139c3798359129e0d2c387435986b2083c10281b30baa01c407080be882340f44fe43cf8dce1d0c28343c99d261edc653800687331eec3dc821713fa3f144fd43878cfa2b821a5c7bb0e9e1edc14a800686673ff428584ae85b705f401c848305b50b1e0d8864084771c1450c41bf8e2a14ec286400d94d6298c32e800c828f1aec5324077877a0d2c03b83310086045424c802d070e0e4c10c82c70fb6163c0be80390432100452b89d9124a08ec525407786661b84199834b037e045403b83bd09322b841d384e5028e0f243ed83cf060a286a0a3c5e122d20c141ec8d6d073218740a385da879f05f401c8f931f1a093c646889d1f7a245c2b48b2717be18a421784fd05ca115a1e4ca4b19aa18a41cd4077877a1f14224807714ed0cce1988332873700e404e841086670e9c1de82190fb615b47d98ea884770934078833304750e1e1d382c686970ef41a585e1185e11121a5c3bd0fb6281a0dfc34b06b60ef41dc8a07070e06fc1c5cb0713f90e1e1a5835b077a0dd650384450fb50d2e1988043077a384c4ec43318b620e2a18ec6cb175500f6375821107762b7a01cc31d007200f401689690c5216b218ec9510ae23bd2172c17d17ce040412b87ed013a0cc478542dd82ba02fa163ca0f14363f145084157851a0a14089815709c601c214dc2c705361d94397870d10262b6458742c78e5e204c1de814914be1f8c0228b0f0dd6142c31d429b82920eb450c87830e8e0a6c40984f5149215ac1de89ef14ce19746e242b98dee400214dca530292295214bca99052b116c3f4429384e609d411a8e5e84ef116c83641d98bfe2ff20eac2f7070a251a0d0c6f118e5065e0ad807082fb13e430f862908e505e61b68d7082a703445bb40d788ba165205ac72d10b502ae72187350d0a31842848efc812f3ba416f4093836602fa03bc097012630e403b8a1d000627cc0be82bb231a34b204bc077143a000c4f9806f15c1024e03b8a1d0126025c04dc3bb1089025e00384fa8127000c4f9407780ee1f540038fe90e62112203bcdc700e747547fe8474800f1ee403b807314e2024c535800714c61bbc2ab82dd0d0a28fc2218c7e800f01dc24b807314e229dc1ba807314e229dc38c8a6b0d56197403b80070a0232842ca40778f72024c6658a59149a01cc5388d9f00ee224451f856f14ee25d413e8a6280ef024c37c86e30d3501ce049852f000f1ee403985af0b6601540498a2f070e001c17b85230d420b4c1e44007945e01cc2d78a3f14d616cc02a89c1012629c47888a770f76282400389f30fa2298c38c85d30a023c0c30e919080e722542da89c10f721eec10b8a0905522962003ca6b1382282449489a30b5e28fc002c48301fe0d5424e8baf08f646445b990e08007026c0f8800314ea001417f8297063202ac4ed8e271b4600a40b980970fb23c4c3ed400599ae092c0558029012e0bfc58387d90fb60a6c282882d017a218c3da8073000a001c0ea8c4080e71f6c0558b43212e07542e0800480071f6c2fe87d90fb61414055829b0052025c17f882d107e218c4418075049602f43da800301ae001400381d5072e0e6c1ee8152800b02ac3ec829b0fb6141404b8029107e220c416886305fe1c9c05a815300ee066c1494003800601cc0028b070341053632f87b481af02ac3ec829b0fb614140148097058e205a055c2ff063a009c0b980970fb21f6c2828179029a19a474687db0bee) (ReplayFast.packedGroup 6 0x29b45338c8314a900c65198a5113ce28442aa875100621fa4586862f0c5a0f6c1a58c3b0f1e221404b416b89ea1f840308b0f163605aa12cc3bf0842107482340e7990628da039c03f00aa1bb47888feb09ea2c6c12c86a3001a1c5c03983bf0842107482390ce807f1b8c7f58f11163600fc3798a3f14d631f463c844314b23e2430380e7153e01cc68487888de704546538a370c522fdc5b081771f321fa43ac86ef9d6a0f0a20ac19f0c4105ae272816a84bb13d47888b1b0e6a1a8c38183c1082a1074587846d1c5607ac630820504ba138c2cd80c101ba3c741a78343063d1bb67f58a3f14b21b9e63c8a6a8dc73c4458d86a90d46089230ac7510c29041e07381068d471cd434284af88da2c3a141c60f19a2181c14184ae8c930d847b84107870a041a124c249239a1dac387437f80a20dfc32486a28dc30b8414e8888891f21641ac41ad891e157426841a5834a06b40a1437780a20ddc0508015046e0a94038846709a614442ca455982161bfa050c05106ee156403880a108ba0a94119902b10090a9613882a504e51566233855909a506ae6cb81b3048a06ac0a146c98bfa0b92358c75707011abe1f88a228d4b023c04582448d430d6443c822a8d1b187c4da45b38c3a176c6cf45af95f20d622cec05f1145139e27384d68b27080c7e5454b810a165a298c60f0e8a119c8e144e790fe0e02263c0e906fe084419341239a96048a258c6eb06da3832230cae106f211b462444018d1a1a2a1f3c69b16090f462d8859c83eb07d47ce437d82ca3cf425883d085cf059479e84e5188a12c4038417d8436027c7d680a4829303b42ee411fa2be187c0168a54812b36944eb854b140900ce3d8835b0a4e139c6a58358804305240108a2d012a0084511811f022a1edc6cf80330046001a08fc021012a00cc08f8021135d047e07f88f3144500860a4811f00421edc04a87b905ce28f40be89bf233a131a173cc7914d1081e7d2838a82fb00cc3db80951b3e30f208fc0210ae21edc04a8d9f00662b143db8007004202546cf80330047179c2b880f10735008601987b7012a367c00387b914a200845208f5b136a008c8ce8c0314a5008e5288bf51465008604a87b914a200843db8033004628cc298817d149e1b9c08f89b500aa42341f38811139d05f604a87b914a2008c51987b70a62008401987bb0cba1abc7ec8b690e9e1a843524023804202543db80070f72294401985af05ce293c653802314a500863db80951b3e00cc3dc802113ce0df40be8207101e2944519880b090633644da4207812a00843dc87b71b3e10042be8095004229040be87b71b3e00cc8ce8f5b136905f604a87b90f6e14c2010c0330f6e001c3dc82070d6205f423082a90042164c3a885b3137111863db8571012a367c0198ac50f721edc0a486b1012a05f400380210ea211820bec7b7012a367c0be459382921edc1be80070f722cb480783a701d2164c6ed46b18f6e02546cf80070d621b243f446b182921ac48ce8033055226fa364c74f0ae21b22367c38b06b11ac62b887b7012a367c00386b10fd21d3c3dc81490d9229a2358c7b7012a367c00387e90ae205243a786b1147a1b262f387b7012a367c81446b18ae21edc04a8d9f1729081e2b887b7012a367c01987b913d6321c1038b9513c5081e8ce82a9135105260a487b7012a367c00387b9040e419a2bec57d14a10c8e192832304e9081e1d687b7012a367c0198207000d1aae68f8a448d37183c58744a58a2a1292230ca6908c21f6a348c383036d0b961a581b68047008c37e89ce82fb1fa4003403980720b92002c17d000902f60be80bc8cdf05f4746464f807205f43ce404f82fa013a325c17d1b91067601c817d033918ee01c817d0fa503f601c817d01f918e60be87dc89b300e40be84d88c4300e40be8b468c3705f401c8780819b00e406642f382fa0bca30bc0390c35150601c817d0a81149e01c817d0a4d12b60be80390959048e0be8039024504a601c817d0251180601c817d1eb911de0be803908ed0e3601c817d0719031e0be8039018d04d601c817d026908060be8200816305f405841e982fa07a22f9c03912bd17560be8aae8ba705f439545c180722b322dac17d0072472a2c7c17d007238da2bfc17d0072313a04cc039013115be01c8bd48adb05f401c8bb08aaf05f401c8b88829700e40be814a8a5f00e47b94407807205f4203452982fa00e431c452382fa3b4a28bc03902fa14a2286c0391b1514060be8039154113f601c817d1b5913ee01c8e1489f305f401c8f6289cf00e438444b382fa3b9a24bc17d118111ee01c817d1bd511d601c8e4a88e700e470e44378072395a217c03902fa393a208c03902fa1b221e7c17d007237c21e4c03902fa3a5a1e1c039086d0e9601c8d90873300e4414438f8072208a1c5c039104d0e0e01c8aac870300e40be8a8e86b300e40be8c64869705f401c8c8c867f00e40be882e857700e40be883c80fb00e40be807c854705f4416429d82fa20fa02fc17d00bd098e0be883a842f05f455841b782fa2e7a075c03902fa225a04fc17d1529025607587b90f6e001c1a280330f721edc10b809f05ce03ac00388471ada037c69c80948317101458c40eb8f72085c04f85af01d600cc3db80070c5235b47f480de81d7181459840bb93a6329c4ea409f813e)) (q (ReplayFast.packedGroup 6 0x59c527825d14ae007c52c8e110506279c20a8a111e66334c66b861a803f008452a8167149e1b2452886ad04ba295c32e801f12221efc4fe81bf1b2a1d3c14f8767209a1a54670818f14a6121c4b8817c837f1efc4fe8167149e1b24528825d14ae19740df81d11222284418287b50be612cc21942838042295470889111e66000c66b8a110c3618bc65c425d8dc605ce6cf86e30d9205cc2a58a5282e729646018a5082cf06fc3648a5105060a64508817313ce059c105825d066610ce52981e714450cce52b8b4d0d16110c2358c7d146505ce5118feb03ce295c0b98a5285330a0c00f802114aa0a34622817f1df614f4199846d0dc21a2c4f381eb1f3a122a141ca59006e284469c8d94806f296414c8a57006e09761058efd08da38aa01bca590532295c364803705060e4c0108a5513ce22c4219825d14450a663648a511222000c4f3820b19a6384429b834b0966294c396868b08da2b8451141e59e66186a0b3c6c914a2008452a86a905321ab40b389cf0866293a0dfc1e5037d152e58d8a2283cb1d3c30e87fb0a9506fe3648a5103a2007c6ca81bf03ca1ccc52b86430e0e1fd4386853b09de142c3a0802114ae028450886430e0e1efc38689fd000614ec277830513ce3b8c61b868b217a1e8c52786f71256273a3a0ca110c3a244452980030966279c32185f30f7e15f42d48c2f1aad1cce37186428e0f1c5c3ec8a568dc73fac51146c98f7a29646728a590f8227f43648a5700421b8c5b78a108dc7365436d876520f11b2634789110a8228446ca8cb919aa1d3c3b2862d0fd6294c3ec87db07be1c7c39086c88a830c141ec80a1122235b4317862d1f2615042ab46e19bca11b434583250b35035e06b87068ca30cfc76f464d8aea1ed229ed1ad0a79152e3f48a5889d30bf47c941978e1a055e145828502ae005426f84e9032d0fbe145818f002a137c7f443ed8f0a0e02193c3ed07dd0b7e4fe89b51aae348a168c7c113f90a660108a550da21aec3638a3314a2018c52742538e46085a109c03d139d04961b58021024a26d416f821315c216c4193412595c2008452a80a1139e152c51986d1009204940f5825319ae0b4414c83278fb6178423690bc853313c41598911149e1f6414c87190dc10496024802114aa1b44050836b12220e9c1938ae11422030427887d90fb6049438b86510c9a1efc71e8a5908861fb43f48db10b6a1a2c527454b8a962b8423387d90e2e0e9c5088cd715c213c448887bf14b2367c3e0868b14a21b8c527454b864a2b843ed846717790ade590854a84033c040bcc34b0401028615b80a102f2008452a89cf06ca0d6c16f89fc89632f6c52042df949e288c48883a714222b8427887bf14b2367c66b8f3319a602741e442b7804229540bc89cf14460d944da80a115c22f6c52080e908da2ef43ed41799ba6092c01080a114aa24440bc8a3305be27f41ae8a23136a131c52782b714a60bdc3ec8717074e28445b78a59101a1d9c3868c190f510ade66b86c50aaa1c646118c531e2a2f1c2fd82b70ba90b7e0bc8a330142092c0108a55122212c452986cb14462b8466b8c5309e20a7444482df08c2293a16fc5550e323c545e382b705bd12c651180a102f228cc0108a550962293c36287bf0e6629620bcc0a1004229541bf89b506ba288c4fe8179149e1efc52c87c114a21ab4399c7330e7b0e9c5084733804229544888cd71e66334c3e08a510ab319748eb861a86ff010c2d8837f185d10561d38a228143008452a89e706c20d5c1b189cf136a374c4fe8a2313ce10542d881070ab2028452983770de2340c52743778b62041c2ac8376814316c437b80a08ab3071c2ac441593fa1ccc51989fd00061efc52c8d9f1632384466d809d082914160018a1087330e6443544299e66244479b83170fb61f643d982fd060214144fe81b707061cf433c84290b4e1efc6cf473d8042295435687338f8229420a7ce61029d1cae1eb8d110a4e1d4c0194379805a1f941bc8ed904221184193844314821094783472794d600b45284715949e00b4531470b82060ce40d18be681ab162475e80d48e130e1406c813a80c71b5c5a48efb03123d2403147078b2a165c23380e100e11c166fb824f0c411bfe6fb839a8dfb0bdc25c8ae08df330ec10b46f58bce2fda376c02d13fa1bb424d46f38cba2cf415f86a08ddb3fac4fb449b960e281a000c0090002126a1fdc3fb03cd1b8e79987e90eb60f3c3f6468185fa3cb22a4c05d0a9237a438d85530bca1e4432982b70c4a0b7c30cc07d1111028605080530029166634085970b3214540c686188b8f15d404f459d9e6606da09fc1bb027d126e2ce845682e337ec593849b1749054631187ed013a38442e3819b0c4102a6054817102a1060e0c181ce8d233a6c2974615813a0e0220ec2331f590c1e59a834b23910b5627b83c30cb1061e165818682d71d0487a40d38196034c34840e798321c42039c3fb026500c61de8030807f18541834031875a01cc58d816b0062396463889e680632c6c788803f00e605ac20e8031123a28e44dd8a65060e285c5298b151c220d8c16a8e0305fe0f3c1488c8f19a2097452e403196363c44371807302d6107401880e70dda1bcc12e46ed89ea3fac78886e300e62c6c01f816b00621bb445880550df60962379c5e119091bb66418a14883b) (ReplayFast.packedGroup 6 0x1b4c0028a1f050331e4513403780421d9c396870d005a0fbc0e586e91832006c2de84d5011e0b3416183491dc600dc0528847080d072e39681ca80371d9c396870d07de00b400d86e903971a1c1408e3e80371d9c396870d07de30640e587670e5a1c3460c841507de1bac02b82df03ce20343df834907f63c6c20b87a901460a3c20d868b0036050c864859102750b7e3b3872d0e1a1ef460c84d507de41744038847005a001416f802d000a15c42f38cb2882b1d9c396870d07de00b429d86a51dc612f2203c02d000a08642c185c287df1cb46b14197832e1c3a1f1d08b0b4d0e963ba8014819f16142c380cf0c010de62d88c7286a716c45104339805a001219ac35305fa12747398681043a1b3a199c5e3144100d628c8034814b16546aa851901490b7e2b885c285a3151400a40df81be2862003c00714e90ad601481f303f2272415a87c1080a2c5413742b5856a2e9c3da42b58aee15e41c78a2f0c462c543f48a270eb6104450540d799a2035a159c72d0dc10a6610b8c2a851b1cb43878c750e1a306482e4283892e0c0c3264065906e1bac0324005800a288a12ed053128108b62d88e9c84171ebc7c140eb84c6180442980d481430fa422a40798ece201c7f283b715b235fa01bc767100e200c3d484bb186e158200fc303071500161058a57000a1f62009c62f00f21fa2002c20b0532086400f803713ce295c0028a51000628443de828314a61d946b787170e1a004c7998a4f0da6018c60c80ea802700dc4f3820b14ae02840028a5104ba000c50887bd14b20a0c52987650e2e1c3414c8219003e1c3c1f7815700260a3466b891104c60a7410b866f10f2226415983810792155c28e8b371e560f4c1f18dbd037610a40dc81f903e603d4116849c8567001452887bd14b2367c04e429f83f2399a14cc20b0fb6295a146c00514a2082c52b87bd0bf61f5c27f8d9f0ca50a0e6cf800514a229641418cd505a10a0e1058a5714b202746298cd712220a0c1d282170bf6194a141ca591f32185212ec00514a21ef4321420b800a29443e0820b13f9017602e81fb0c060c6c55186911175082e0028a510f7a29641058d6d075a2842109c91b072d082e0028a510f7a367a052c50b0e1900160028a57075a02920f8c6ad0cba2ba40fc845103e2012c1b18f471da218ea0f8c6ad0cba2ba40f981fb1732114425384a309fe11f42b680d30bf218ec2c440b181c604d2052c03713ce284417f80b1149e197428f800514ae3fac05240b1800a295c058880920a21cd40dfc5cb161d04ae4048735161e2b6423485ba8163001452b8037142222c40588a330de204aa058c0370042295450888b104962964058800514ae126435c8be50dd614dc6698e1114a601f43a8855511123b520bec69b20a102c60028a570d364144052ca591b3e300c58d8a52800b00dc4f385050042295448880a5000a296466b8e110162293c8f88f330c3605ce10b862f1d6a22dc3f6819f2039059e2fd83c30cb503ae34387a705ee085205ec79f0e1902c60108a55014a294c5ed8a41000a398c51986b914b238441c9868f1632367c5e68cdb09060b042be819f0c421ebc19a8698800b028401b89e71222123407580b118720012058c5750ae6189c31585a1013e1272002c0eb091a028401b89e7016215d42b98329122226d416f811916e600141118227013e17cc80c8eb08163029452987671ade2f6c520801f006e279c24682fd0042028452a8911017a28cc0588443122503ae052848d0652294c1f88bdb14821a3c3ed85e1003e079c3b3861d0afa16a46b78d57017b16c406b40a78e424152052cdd3006e279c053875114b2029417e848a814b00dc4f38021014202941258cd71222314c18c87db0fb20c5c2f085fb0e3202f41318a4f0f6a214c23840a7814a092c0108a550d66029c0b38c5319ae03aa0b3c5531d5503ae0108a550d66028448885d505660ad434b87eb0f62296419b848a814f008452a86b30f1a356c38b8719146601ac52740a58726273c05289fd014e1efc5e68a58814f27f43a887bf14b102960108a55006e279c05086b312220bf4111891f03ea0cdc19d8a4f033e007c0758d1d11a2198c6a384070e2e1c7c131838b014a029c2328ad0806f0e9c01b412587be405a01bc16714a204944fe8a1102e6294c0be8a5919aa384401b417d877a295c258817314a6007c3b383bb15c20ee455a8845186e429a0b9c12513fa284418283bd02ce294452b802114aa02844888d031c4a293c52c8379139e1cac563403782ce29441de8a570042295409289fd1222335c6f781e5006d059e3de868f077a295c09289fd14b2150439e41258f820ef452b891114a2059c52c8d9f163238446e98c030fb6049452985fb007a293c2da873c82cf0ca4246403f814e0e3a01bc213149d007e01b86e314ae00dc00f803f149e1efc0b386af1421059e4fe80a10042295401b801f07a61b2452881f1060a279c87283390416273c5e18d56807f02840108a55006e007c1e986c914a2197401f8a1103e2279c3df89fd060a344419c89cf1aae080c5e1403f806e1abc00f4037803e0f4c52c8037051a05cc52b87eb0e9e2d3438740378d92294400f83d314b2284401b8a4f02ce295c3f687eb0a9600fa0b3c02114aa24443f6862f0c5a335c0f2401f8d9229440108a551222))))) (q (q (q (ReplayFast.packedGroup 6 0x164a157c2af13aa1b4451c45a180a210322ccc74318e9160e342868b0de2253a2bec4f513c115e6080838e89eb0ce427a82cc8aa7305400a44f58aa613d22b6c3ad025513d627a87bf075a2efa27ac809067213d43de89e511be3f8a2a9c809067241440be85e113ca15ac2c284430e6a38ac58783ad15b231822a6c1030065152e1878363046e000c4df45418c7a1c0466d42e389ba03620e5c7af039505c630f8170812f025c171413585fa04d20d7c301035d049e31481268a7b1ec4338419783de065a00ec5bf003913be2df84ee8a7716fc32140058bba001229cc5d9000903b6076800482bb0574002451f8c0a0012276c609000913ae306800482b30564002415f82be00120b2c165000913a6303800489c3138400244e58c16001226ec4eb0009134626e8004891f13b4002448189ca00120e5c7b1039505c62f18170833b009c0ce40c7818e0c62231c35709d110ee37b86fc88130e4c7aa42cf859e106a1bed14b08350666375819886df1ab457340d3804e034a07ec8e101f90426378810881731b9405c436d80561802083c5b1020d06b636e81ac86a71dbc3f8412d86da04b2173c6f122c10b765b3847c857f1dec227426f803609ba132c265080d0a9688b841a846f473c06f41cda36a105a0e2d105064106a68d9840682f7468c06f416ba186001a0abcf4d083505266c38006827b10ec32240f38cee121a029cbf716c217f42fd8c53013a3ad41e4402d89fe357c4238053143e1ae463c8eed005a00143ad8840805b211c4f08053143e1ae41b184ff0652120c66d8c79172a00143d78575005a0afc517870103d103662eb800480ff176c00240798aaa070c4338869106a012c24084a707860fa43aa86f880a736a427f884700a61bdc07940539b5213fc4f08363135e0d44029823700f203d40858aa7108e1a3c0a480d911e604f203cc9e11b520d8c4d7884700a20d4403c808d1cea16c4510807f01b228bc01680050666102203fc07913c236a42ae8363135e01444238351011a39d42d88a210ad237ec23c84cd08862f7c2c485e106660304002813b039a05ec7ac407980a636a427f823700fe211c03c80f381b21efc51740d9980628a203ccda909fe014c11989e100f228b400180d907fe282a06cca2d0006282c1be80f280a727846d484ff06c626bc1a880d900a6055c1a7816b002a01e41ff8a2d0006282a0b5c35109fe36a44f08363135e055c06c8051054a09c4423808d0aba39d42d8816b040a28842b485a708f21334221845f08d22f7c2c480710666030416e800482d727841b189af06a213fc6d4815700a2023473a85b1144203642ae827103d60a9451286ad0cba1efc517850d0a0219e4516800508862aec29c84cc82af0364029868f01ea042c55381498aba211c5f3835302ad036602882a504e6211c8098cc5011e346c07a8be70b5a288423c85b10fdd022e2ef800480f313fc6af80790d1e13fc1b189af0216211c0c7808b1b520ca41a88a2f020a287c0d485b1144215a406c8a250cba14040028dc505ce282a082c6b909063bac082875b0eba123a06cc57b0dd6390c71f820501b205ac41b846308d214243a78be5029231c400240d98dd6390c1028e3f021606640e280d91fca2f9206cc45f01b233aa0d4c6f700a601440d5884702ae151c2ae8659002a06ec08581a9034a06e20abc0510dee055c268808d08f230fc73a42e78e5e440400a83ff02ca0b9c1b785dc8a3331d423585b112c61d0a282cbdd14dd0bbe3d387a305de10a215aca071e7e1f5a010c021056913fe01090b8812b008404a41fd804207f208fc021023d0e46010839088930084224423b804208ea25ec0211b010036010800c84df008413742258042089225dc021226512ce01090bc8963008486c44a38042432a24dc02120f512360108de6891700842db44878042275a23ec021124111c6010881a889f00845024433804229b2214c0211031106e0108a72882f008451d4415804216f2203c02114910fee01089ee87e300844de43ef80421f0a1cfc0210e050e360108a668693008437d43218042297a16fc02114f50a1e62d801083cf12140f38ce08037006c03cc767100e1cbc03c86b7161d01e64038b6b050e01e43b3818d21ba0f1a143c72f100e1d9c35b8efc8037006c0168a2d01e7113c3ed401b81e6006c01680050f7e1ef41d38287059b2c1c4f84287805a00142b88287160e29a2143c28705672c1c53042878cba1ed417e849a81e700b400280f3160e286a079c02d000a15c43de87bf003608645348a0701e6298210cc02d160e00120f3c2bf0ec1072e32f86610719055e37b8286814b0084515403780423fec515401b8042006c05280370ece1cb40f7870d02ae38fc34586e90dd6015c8c983211bca0ec4192850b1ed60acc2db41578036029401b83ef0ece1cb40f7870d02ae00b400291990a1214f406c80bf023303d447940a58ece1cb40f7870d005a0fc440685b9074e079c8c9854c806f006c03c87670e5a1c3426a802d000a1f9401b84250432211c2e1403780421d9c396801b0e1a01e40168c75051a16f43fb80a51b9a166200dc01b082a1d9c396870d07de00b400281cb0dd21b4c60c803701461a2c28482cd03ce20343df8f1b07a601c41dd8571073e1a3422d81190ccd0b363b3872d0e1a00b41f781cb0dd2) (q (ReplayFast.packedGroup 6 0xf22025c29501aa01842eb809519820374178874f00020d5c2be89f309fe0bdc3d2881313e21f6c2f0859b08da012a178c00106ae15f44f982f10fd106b60d680b885e300041ab8666859705942e781968103020415c40d5859600041ab857d13e6199c06a87e885d733541c042cb835200041ab806109fe0b2c169cbdb13e10b2e2be89f310260eb42db84cf13bd0b163f48be10ca50ad61ef83e107910ab602886f7208e0ab413a429580020d0c1aa83fa8527349420d42898866071413e841a84ef2dbc06f406184ee01845a6841a80c3018427f427789fe018400083570e2e023a138c3ab0e8507c600180de8377349419c408f8fb227c2025cb6f1fd2277a000c04b140600040dd4079901a0bdc8008825074900060008079012a023c0258a030dd613fc17b82950e9e02f20cacc190e1901e60258a030e5a023a025c04b00f207c20bbc0d909022c3a0b3cb510aaa23f411f8cd718a61fac317875902ce0f2203cc44f000207344ee855506c623f419c8079140e179c37a8cd718a6349432d86250e3e192a03cc001039a023c27f90510bc2116c5fb404b811e09c400081cd089e1b2c4ee836311fa0254125855508b62fdc5b08177032a070c03c8869140220d436c804b094e1cd460442718002073422786cb13ba0d8c47e80950496281c2aa800319ae314c11f81a303c628241f283391126349438f8216847f23f437a805308b107c60b5845b0fd9078e317862d0fce1e3c61d8ee90c32025a0ddc01b1411067631185e70dfd046624080d8811f071404a8119011e280c36f84ff033a0eb44fa8001039a13fc0dd8a0906722c6c70b81a88377113c00081cd140223f44ee84ff1c22334c29b834b106207c411f408f823200040e284ff0f060d2404783ad13ea113c00081cd13ba0d8c22d8b6109ee06ec3de8a0883773e646698f010785046622781c5023206ec1d1808f09fe0eb45df8a010cba078a11fc03113f5078e3da800109fe00c42c041bb838a0464500865d0002073422786c509fe02543c182f7033a3b345878d330e9e2da20ceca0713ba13fc00187db0fb227d42f085e70e2e3fa40b1c481000a05941d085cf0e21046608c81c502c6067404a84ff05ee00040dd8eff161e1c5c3ec8a068377025427f82f70971067600081cd089e011c362834309fe0e8c2aa808f094e2c3c221845113f6183c0ce41638002073422780470d8a0d0c0b183a30aaa129c221845113f6023c3f0819d8b3604dc2ca416389fe10844ee8813140e000c4fa84b91fd104660e2844f012a13fc1a8842705260b6417b82f10746023c1e08163046a09c44a1844f074600040e686c50231058e27f81c5089e0e8c04783ad078200040e686c5051e04662aa86470f1d023e6818a068003113c1a1809509fe0d44028816314021b940008119083e0a4a000c44f068602540b18a0108b61b9404783a3000205ac4ee836309fe0b9c03181a901b611143f48655117e1d643ab86ee81b70f0406d4163889e023c1d18001194e05aa09fc4730b1104662278343012a116c27f811908f209dc2d685b1051104662278343012a1b94047805106a204642d8823f011a1fba08cc001089e0d0c04a808f02d61b9402883510352160409f8af1099a03d42218f0719d5029e26e870c811f113c1a18095011e146427f80a70e7e1c5c15a40a78a3202042dc881306e9023e27f8095089e0d0c1a886f703aa014417b827503c6397a040c1d50dee0bdc169834d0ede02e200cc6f705ee023c2ae833d069900062278343012a014427f835100020bdc37b81d5101a01cc3b98275125a34cc04081e32002058c39f8c808003113c1a183390232281c2f384ff003207241d18095093223f44ee8c23038a0b9c3768071035213c42b585e71846029c816858500be0004451800308ae161c005819c823313fc2278343003206ec08c8feb13f50466162833880330ce408c80c1003236cc0d4401980323fac27f4019867204643768339140e179c06080190351046604a8351023233aa06ac343005a04541d181a90282049c2b487511cc21d6406a8cd301e227d41d68a0681ab37ec5f3856902520d641ab810110a62be455e80d482833f5c31486cb0aaa13dc5b08b3b1f322f9c0c9864b0b1a0f0a09fc1a9012a0d0c2a38991027e02342b185650a2201440a081b1174a00120a0c343059603d483588f300fd04fe4c8854703520e8c1a183510c02050429a82eb091607342b38511174a0ce403f816b1a3218a409f8b6085d7050429a81a90a8e2644300809506860144165c1a906a22e9419c816b0c52245c32c85e1037624f403f41418352151c4c88601012a0d0c01683510ac6159400a824500de144402882eb0596411c26181411a322e9403f42cb805a025400a82eb06861594028851313220d44378827305a60b2c388460181ea18041ab845b17cd180607a866717cd0426028845f047204222d7c57118e202743fe8fef1cc216ba027c61f009d177e187836101e50b5e1b182d68bbb1bc41bc45db81da14e22e0cfe70b810d561aa83f085db117c06d823983921c2209ec6d90ee208e417686a70f4e04f434245d99fc213947f245d788ca1a122e5c6d915c916f627585bc8b7f3b5c2cd859708d610522dec4e500e116de3f184e5161d16d606c910b000916a62d88b308b2703141b6444d889a) (ReplayFast.packedGroup 6 0x9d44588b8f01be277c016831e82c33f240bf801d0e5e3f941db81630a76060c51f861f18f215c453587650f8205840f782b11bb23b6c06e859a8307058c58a8c7107a61d3c6ca82b10306165c2cd84151db6143c84f816105160e8424980bf0a8a154a0c1cd9501ba10540c18ed718ae3c742ca81b91db6143c84f81610516124c168417f945e05fc2748cd10c220a843238c7082ff0bec23887e3153e06240bf859b1db616cc51787ed080a1f0483342fb88e21b6a178c18902fe166c76d800483ef0edc7f28ed70b223c741fe840b09be00541ff81b883a316a47f241c59db61c4a06bc59703120ed460b80d6803b0bc43df801d1dfa183c0e281d103ee0bc472382250672045427883b3120a282c50f8a29108e27dc2b880110aaa09345b0830504be11fc1e1864b1a9630ea178cefd0c1e02940e881f7022a0ecc5178a0b143e211c6698b6f1aea04146af42318f8235d20e8c2310f7e3bf430781c5076607444828a25145e26bc5058847162a0f741ed85710b462cac1c0801111e603e407e843708621ed41ca85cc83a33bf40e884670c1e0ecc0d9c1b30b35074677e860f0766105415b81d1058e287c51789af1416211c58a83db0ae223cc5958ec901f90b1e30781b30b2d0a5631b8a3f08fe18c469e4231846209b419c4231876608c477e83b3080a183c24080d90c3a328a144c2a9135909b620989f68463101458a8a2e841328d463c8a5a83ef03a410441c59dfa0ecc3a4846d0802166a0d9c4810b69040e2408004803b040c3df83b306a2040c05281f702d23bf430781c50462119c2ca806d039e01bc12483d303660d3c4ad8233010a0074298844105f612d425b8322803b01b427084db003a14ec0dc8014836701b407a8aa911e616d426881b30a7109264238ca28463183c02a841509660adc01a846d0466080c096826b0f820d243d08ff8838b071420a859683ef3bf430780e902060d041d981f70e8a166c2848c608413119c1e841f782061efc23881f6838b166c2338efc8207211c1d98103041228bc6288338820708c401b81c5108e0ecc1bf8115078a2894517890513ee287c50583391c8e040c080832b1bda15c45148437049a36bc5b04231876608263f2818a838b1b5405241b1834640c20d4c4af18d5068634581eb063d05ae037806d153e0eb400b40b9961e183c2d4406188ba0822025c26b04da1bdc02a402389021c4a000c09509fe02e417b8061052a000400c86f703aa0d3411882488003012c08f8023067205ac60380230672012c27f80b90536106c0b5847d00c20a5408a8001012a068437581c523e2335c79982b51631008e02584ff0172008c14d841a804702e40008295022a006c0b5863300450696247870c83430bdc3d3829b08360bdc1fd8c19034201b42ad81f105ee0c9c6bf85cf0f2e04ca0d0cc191dfe1e5c38640b98362012c0d2800701720ce420d8fc5035102e605c8295012a16c40d0804b034a001c19c81b1051106fe240917c834b012c0d8841b08661f9414a80950172014403084ff06a206fc2d885dd038a12c438c86e5084e06ac3eb85e10bce023c29c81a5002906fe02581b108362f6c0d441b189fe2c3c0df84ff036220240b582c70c3a188c08c42c7809606fc27f81b100c2202424d84bc837f13fc0d8880902d6012c04a8061017200041fd82fd0c1e13942888515035215ac0df838d192e340419041bf8c4606a414a809500a21b9473884cc8363012c27f800103621ef41d6827702d506c60d8860f035213942b5804b09fe02e400083fb071a06fc163812b1fb20712163c04b02d6188c25e41bf875a13fa0d8cdd709fd005e04784811a5a001406c81b1002d02e605c806109fe0bc40df8b0f09021c3400282c701b106fe0df816b009602e403082f10936037c267800085e3012c21984170aaa06fc5d9816a839b17d472d858a837f02e427f83ad0672012c05c806109fe0f9c0d485e3082e15ac4048ac9064206fc82840b98172012c0e6838d067208d663c8416840b106c0f883fa839b1ef405c41ad840a08d47d640b982d6012c2198001052a02e40d6862f0c5a0fb4025841b086611f417885fd0bf60732178c04b083610cc23e87d70e3e1c8416accd7042d0a1638684811fd106b621984170aaa106c23e8cd70cae17ec0d681cd98a6085a0d6c107086505b63ac86b0820f1e1466a86b10fd102e620d8cd70866045405c862f0c5a1e141e140b988660454053c78519aa1fa43ab83c2811f1de4053408d811e1c3200cc0b9011a006206ac70d1ade023e2408070809700041ab88f90afa27cc27f80d505e2012c0e2808f13d60b5472c408f82da0bc406a809500020d5c2be89f300c20a5427f8107039a06b41d187590eae023a0d6c00106ae025427f829500c20354178816d020e1d3c3d6870c820f15f44f98051020e16c45b789df035a1d3c387870d050a2644038850909a505b602581c505e20354000835711f202542be89f309fe05b436f89eb05ab1d6c58d89f10fb21f6c66a87250bfa186a0b6c2f100020d5c04a857d13e60a541d18e590eb21d5c37281cd011f04542aa866719aa0b52025c2f1012a00041ab857d13e6012c37586d91cb1012e06a82f100020d5c47c80950afa27cc0308295022a13fc02583a31cb21d6435185cb13e21a14236807102da023c38f872119aa))) (q (q (ReplayFast.packedGroup 6 0xc6e6c68bbf1162284c4ef8da1138d0c663d885a51ef50c2e50182a913750c1e31a862085f707e471c83e919cd084e0dc8fbc836b38945f4830507b2084a09cc1c5027206d424c81cb098a0964780829719a63e643a8835915f218a41e589fb13ba26ac2c08b2315d63fba158ca13142e277c50a875105610bc6171853902ca0052054c5e30c4637dc01080a90fd2217c0b642899f0a30020dac00f077a04e40e584c5051206d42f08259052e1e1c48b42598c52431a0dac055036a0d2412c42dd852e10243f38b1884b3003c12c8dd6836b04e400781b505a305ac0074289851218a41e5428993f627fc4ee89ab13f203447b641b5836a043c1d48b14836b0a2471089bb036a26c2144c9ed036a278a09cc139039618a4274800f04bf3d540b5c16b161d05366b68b83113d04e60e281cb027212645df820718e22c543a887e704be27fc2b8814d0b5d04e60e2813884db10dc33a4139882a072c103813909d2092209ccc71162a0a5416087e704be27fc4ee89ab13f215c409c88f284bf35b414442498b2a082e2cb8edb0b69081e50181a722a1072e1d6800e838b0ef400740f3a34e03ca09bc1370b11063650189ed1fb229920b0c4511b5604de31c80cb0a5d045e065831882031b040ee816105fa1ed464781ca81c70bf409b86bf1f7a1e142a7865f06b22be41c58e6502023e5a00ec10118d9003e007917b003a045c007857d1442038c19c866905fa05d60b88fbc827b189412f8654815f14cc103405b8bc6016c2c2861f002231dc57580af0911034e069820b0635046635587b4822f003c19c81c50ad6038c39a83b30bc6161422185bb09aa2eda071c00f0f7e28940e2800f00360ce45148db3022e016c2b589f704da211c08c81150caa03c4513817501c60f0a08cc7bd001d045e0078339003a0cca066c5e30041003e517800f031a1e0c00e8a2106660086311856b1bee145c05785850b860274793842b09cd003e0c6801d0042046408b800f019a22c409e40cd822e1cbc3758cc117ca390c342867d18c2083c22f819909ba057406684a102aa091209ec18d022e282a08cc01d031a008408c800f0e5e282c45886eb19822f9472186850cfa083c22f819902ba210c06640ab816a04f4051400f801e02ac6b284811df9008601080a48233045c0c64021804228940c68a2f003a1f04513865d0d5a475c510890506521e0c1248847007d045e3978fe509ca058a066c1190a7213ac0384021945e0074066802d04ea008408b8405177e288451289f713c2282c513865d066e37146698e110a45045e010801d019a00b413a818d144228944fb89e1144e0bf408b83df07c2062e32e86ad1c22153c3da84750701045e39787eb0fda1d3c30e81a503de176c27580d480430074066818d0f061a3c08b84050041045e0c6872f0eca1c342408fe4819b0ecc0c540af8bea02ba054c56b0b0e02a478f403f813a15a43fe8af11bf61ed46da83810c420c34185803f03d2033418381170cb108ae291909883ef07dc7f9411989ca04620c6c471145e00741158735001e1f8c0c682810e9e278463885d914160f1c03a82ab08790a0639a87e3031a1c3c38682a115b201c2115c28108e228bc00e8a211452289472a8a270a0208ac4f087e905632ce432e862f0c5a1fac7de832f057a0bfc310428188e228bc00e8281001e011436b86d911620a2c3a78c710bb2282a145c7350e1e1c344a790c91c550a063e0828113ed0a0e0538654850328bc00e8a21144a241442380398ad2335401c402b8056009c014900b11f109d616e88f88457327c0fbc4e51df907762b585ef2271075e7c9855680432efc0009171165e288401089f683a3285403a89ea839f2e444e041c5803a28820b7c3810696085c1798453134902ce24b8381016621fc0b741b983ba08aa0c9c44b0d9d06263da831515d100fe2b48ec917ce36ac2d1803e830715a401c41618ad617aa09bc63d0d69019654f808c80431c2c6a58650803b0294010801d00ca04dc235873509e6160c3f9870e826f019419c8a1f05021ef403240d78f322852032c065141628bc00e89e1005a01d417f802101ae1bac0b0406580421a242388a2f003a04dc6388b150e9e0f4c6ca8fe508da01920b0c1d7062d007e180801e81af008423884f28043289401087bf02c2007406b802106722efc64c8a2681af28940108fdb02c20b7c00e884d01ae211c19c88f30ae2169c3df83390ae212640c187b50cba28047538101073a2bcc0e841838afa0bf437641618f7a008206bc01d00423f6c2be8339144a287c4238a290ae223cc4388ec916c213dc7988a270f82064c482826d13ee045408083990385008651780a5003a00b4010884713c22c0c3f68d75144a1f04513865d16a6282c17f84111b8a2bbc24a857503e60e3a030c48f00c100865178137003a008429d81610db63f2423881d101ae1cbc7f283b708ce157c0e781f70b3505fe004843109f9058600e8b1518e20b044f082dd144a15c469f81b11e622cac03e88d70db611c43c1875f0cba0a0a09bc4e90db611c439781631fc9008651780a502fe04dc0b0801d005a27846388b15080a287c51287e70306008418b41838f660bfc3e0910e82733b2479880fc826f13a40b0817f003a2dac39782f1078e32dc15082ab038a166c2ca80c1082a04dc09c8ab50f2a) (ReplayFast.packedGroup 6 0x27cc4e083630d7e24a412585490ae218d400888f30f8229ac32e8c8f15fa121402740158012298c4f98a0905fa0004080800914c6016c09c8a4d01e2045453886bf13e6282417e80011252003c1c281cb143a249c0b08a3f00a2109413380b11b6a29ac3728427027e048c38b871d05e6023c3258067002a333c06081c7069633ac07a8f2c8247053c091878c827f092c16c8ac1208e0a442ea406796b6019c339813e82c31afc31d87b51b6a058209cc0f1001e13a409c85a9161d04e6274800f02d600c2078c00913e6282417e800101e204066d089da81e3002453886bf13e62824000892901e229342b5810081e3003c1c28115001227cc50482fd000229c46e188f301ea03c42d880510846050a078c57101e2187c4948a3f052a155463c84f716c2380c0918c3b0c95036e0e590ce80b700244e089f31412016c5998a4c80b700244f98a7114c600044e0805b039628747688a0905fa24a42748d7b07ae0b44535800d08ee0bca05bc4150491016e00489c10552282200ec55505fa1afc18e87911a96323c2ea4009801e0ef402d8009003a04e405b80db0e6a072c8b58141828205da06dc0b70396036c3148c030f82074206dc009016e007406d805b001e019617385bd00c9036e09c800901b604e405b801d001205de39a81cb0f820714032c00f0e6a1f0458783bf07821204032917d176a190417140b78396081c004801d03962efc000813900b602dc45889df01b6054e0078b0f062e11a471640db83960a2c5f2869d073d02de007838501b6072c00787350b6e2f9436c80b7008f15540dc86a9008e09a434184a68273007400480a1801e01ac587846d09020c2200ec01d02720c7a00ec139003a002431180a102a6300c0e581d082a71cd436b88e9068e390c3bc846908be253c277871281430284145401d8272016c0048735003a1f040a0862318e2300c7508df9146d050600782e70de20144660868505da117c815401d8012003c02d801d01b70b9c37880da803b188c004873502721fa43a7870d219238ac63581eb003a396209cc1390352002209cc06b0011016e00783bd00b605040a9813903a600220a9c05b137627b40048e2102ee291a02dc00f077a064409c80090e6a016c0e581d301e622c467b89df135a03440a9800f161e11a40d04153938e1b344ef80d1120219a43ea828b141a1d3c0a98555063a07340e08c3b0ba5074e0e5800f06e2074c3788e43041e036a0e9c735001e16dc02a81b8838b16f427584e5043e4324237870d22fa2ed42a18bff011506e60078b0f077e1084011848102423184135405b801204e43e081910cd215c4638875100b63a820dac0630829064609c8009001e1cd403583c50322253c0da8023161d06d6004873500d60f1409c8191129e02843874191801e38ac23587c1006105de03583c50283072c8b54139801e0ef409c81411162072c0c84139801e0ef40a08009001e1cd409c803108d6160c387874f1ad631c427481768273002400786a30dae105409c81a98e6a003c638874f0e1e253c2578e2a82830024035814103960b7412c414180d61cd400786d90b96072c06d8be480d71cd4007806b035200c205bca3713f23894506401d80020c5c0e58bbe80130024007801d016e090c52e802f0f82299432e87b5212615c409cc1cb036902de0e2800f0012090c4dd89ed14ba02dc532865d0f6a424c2b88363001e00c427480c3961e119c48940a18e9e31c2004c00f077a007400487c118b10026050801d001204e43e0811506523c046698f99018618a460181410251030e4f28ea1148a1aac3f480c3127d002600e80a103960454194800f1f3204e47808cd30f8200c424c85b1001206d61638b0e801331c4311875111e616bc00481e8827300740e5862918061f0450a40c38b3e3712050c0a1018626dc4f48a4321b6072c50940c38142003c06188b1075a03cc5c78cf7138e26b44ef83191801030e00e80a103961f0412583291f32030c11b8f0119a60d6443c811702720d8c17f8fcd137104e64f588df1f7a06e459c411793660d8c4f240c3803a028435f8f9903961f04426824b0652030c31781391e020d6443c8117036a0bfc0c590db137106d672c89eb11be084c8324117936627945228ed1022d04e61588a0e81871afc7cc87c10fd21fb46018e591d4204e420889b905fe03442a784750511028605080b718b1028605080b705ae31ea05bc7c10039028658c81cb0af6007400787c10062126409c80a1194e26e2050cf011f32334c1a584110d7e2f345cb802b0fce396417f8ed105e602dc21680a0816f19d413687af01863a0405b41399f320ca43e08a151672300c15e862f0c41045e78086bf179e19745868b3923ae0f3c1ee86a10e36074a00ec1cb040e00744ff81cb063500760e281cb00021afc015801d022e27d44ee89fb124e3c046698f990a9e10bc0fd8aee822f072c08b88b1171e3e744ef4117839600045df801d04961afc0158f990f0a3e341c0835910f206d44ef8117141d00760e58139001e045400e84e90c52097a00ec0011f321afc0158bbf0c460274601801d13ea334c2b88d3f06b21ed41268af91cca0f0c5b0401d8c460074083431f819a291a08bc2fd0a9e11d43da8117086d007600e84371bd90c6e5b78a12827304e40e5800f077a0c6a05bc0f9016d)) (q (ReplayFast.packedGroup 6 0x8453089e91f8a013438a40218042002c00080390f82013a010c0090172006c004800b007201e401080b101061144015805b14ee29a432e902f03121ecc31d818b0bf237da03cc00f00b61b1450f4021801600e43c180790006016c36285f7147e28343eb8021018d016e79980a90056016a054c7b1018501e600487c1140e01ce0048a7719aa2494845818280730024169400b8012002c016803913ca292c2ef810f00d3000c5074039801600b401c89e90bbe0d8c37b82f7136e02040268a63101a01cc03c404d8012143453040398036002c00080a90f8200e400580a9009a17dc5c6404d8bee0c4c60d403980120ca453b8a690d5a197484590a504ae1fb46e2902f0ffa1882005c039148612643c1801b149a28840048a4b13ca335c8f8890d1e66085c443826310f220d40db8003141e043c4e68c330d8e399c77882e1009a09441fb852f0cf201a4005842d05fa08bc708861b0c5e15ba01cc009007202e68fb8a60807302a424c803901631e0c00d800901623ccc81680b91602030c02d86ad026229ac82a91f11bee093c7bf829901a2192c32d40b9801240b479987b10f660c04181804506da1ab40988584816300244928a7714d21ab432e854f205e02c40c587b5191e18bc75a8df708e637442fc81b681631ab40584039803602a405c80391e663ef4061c7af0cc2030a063c71700f71d94142403981722c0434780a90932002453b908b214a01ec1c4809d1e621ed401c82570ffa10d407e81288187197c0ec80d2817302a43d982fd06020c0c05b8f33205a0db42c287c11e7d02de0048eee8163002459382fd0f661ec40228a7721161fb412b803e815300244f8801b024e27ca050c3110cf1020617b8385055901162a787b51e6640b40224075821e177a035c5730aea01a602f81b711460e0c22a87cc80cf1ab489091d71e661ed479887fd05fa0c0c24b861b0b561bcc0f481f906c201a2032c15f108a0b2a027c08300ca019c32e8083109a013c2b48f3080cf246451b856908a240b45648dab0bfe032c0c4852f0b39019600490a5147a100c534865d0311016e2a7804f9e6640b480281b708e61ed4022c30306da0c5433c403188c60a7c4e240158f820002007ca2d0013003c1de800f00120054018880909190056004805b001e0054018880903960a6c3de804502560e7a00ac009080e0fec00a844f064200c419c856b0f7a3f641c6403180ca00260048067001e002458d8030808f013c5314031801200c4004801b0ae20054000806b14c628244f98a4d05fa011a035c00f075a028200ac00f077a00540358067801e204c02d806716d501ae00783ad001e005458d87bf00d6016c0408c0b00ea298c4ed8149143a043452685e30ad63cc4336849f03ba2afc713836c80eb1e0c03a80cd141d028602d88b10152283a040c031002901ae007829b0029019e31f8b0e80cb016c0e584a2802b1efc00a800708661f04050405b801e019402d806500d6019c058800f10262c6c1de801b04de1cbc52689f314d6178c30f87cb17ea020451f40b180ce01ac007806510260ce40fb87151412000419c800f00ca2c6c526881303ee27cc494800704de072c3938a1d026a08a41ea8d9c80cf01ac03280b10ae2003c17b881316360ef400d8067149a27cc2e785e307ea04cc0e740b180ca00c60078813006101ae032800f10261cbc033874f18e216da033c72f001e0bdc40987a9057230647b44065801e00540328067000e41448278b0f075a142c2e24067802a019c20380650cd2003c3ea8735023e01ac1c686d90f8231ac660844f15e23d6c07a83f10212072c25d406b80ca003c00a811f0e6a019c203806b089e2bc47ad8bf501ea0fc420b86f119820424342406b8fca019403380150866320c39a814103a5019e0358065802a019403387bf000d019e00a843300ce02861c68751023e1fa2032c015089e0c84033838d0cba003c032800706720eb42b88c2901bd01963f2806480cf1f040334065802a001c032844e80cf005422787bd000e0054032c1cb04ed016e40986eb0089013e4ff84cf142500c635e85b6802b003c1de800980120054018804f001e2024022856d073d013e00480150f7e0004007817d0afa20241d6843d177e3452018c009002a003c40487770501005600487bf002a00c40048001001e15f419c87e5084a0eb45df8119008e05c43da40478bc6031a018c7bd001100560048feb001d002600783bd001100361bd81c901ca0512004c00d0012036a006c015001a003c01880a102ee0194006801503a600c600489f3001a00c451f86f100d629342b585e3172216844e04031801200543e086e6802b002406d8015001a1cd400489f314120bf4000800f00d60e14526803102a61cd400785b7039600240358a71147e011c5f240318ad6178c2c2844318d61a1453586f118f228fa00ac00d001228244f9800f13822ccc526806b00b5003600480db001229c45318031149a005402789f300ce072c08680b1147e01443e0800d0e2e072c0078373037216da058c929117e0582033c115125207742f187c10c3e29ac5e790b28063013c018801480b70eb48674031801e1f0405c8030809f00244f989c1009e293400a8a630b4a1f04006404f801227cc4e08363002a298c538800f0396433c086804f09d2030c27480b6809f) (ReplayFast.packedGroup 6 0x2740db805d00eb06bc2f9405d8ffa174200ec009002227c4534800914ee1ab4817865d23ae24943c18b1900ba15c42b98575003a286c0328061140e335404f8cfb1991018619487050bc2040c7f4401d80121ab4817865d23ae24946698411071e07cc1b786790a06007202ec65d0f6a3cc4181800914ee24941f187fd092d0136681818c80630bf4878401d8012249419f8359119e007c647872880330c1c58a40138f660c343fe8497067e0e0469f88b311ee0e3a008c7bd00260044004878308910046009804d0022006400e800318a6284c66b8f990c5202743ed87d90bf61c5c4cc818f012100760098d0300330024005801100261e0c026857b14c20a9400c824b003a28f43a680091f32249431484f7122e2d8404e8ec91d6a01f41a5835911120bcc00f879100ba025a00ec0090dca01848458b190fd20f4c3a787c1145a01247d982850b6201441c28cb9030206ac2ed40198012004c53080110f060a94005804d0af6276400c8a3d0e9a37cc0048f99124a18a427b891716c23ad415d834b117a0bcc75c8602803300240088a61093222c40268629014228b2008c0130d1e006413e89150bce188c5fb8c710eb21d5c294801080330024009804d124a298463886370c461d6400c824b006228f45fb8b610bd2179475a834b05e61f0400e8a068063002434784990f82281c5b780108033002449288b10062006451e40318d1e1264008cb150c4615c4018801080571c7c2f887d6803318cc76485710c6631c458a8f3103620274636816d0af21882009c009009a00ac0098a77000628745388075145d004e00980191451024604784be8033002404880130056002c36f80190852024c3b28b4d015f06543d1409381522d34030876506a603540cb81ef09da14e40708092815318a41184091802628a40048013085200643ec87170eca1c3c386807b0dba30645f8407b8e1e09043d282c305f100660048a2d002700ac009807b001229743e08a6112ee006203dc0130056013403d8091123a069c5e68cd71e6647c43f6809d036e1f045018cd5056a0d2c2968cd88123000c00cc7d90f820bdc36f8717018e12e40478c8b0c522efc4fa8561179a2c6400c814c80f700240158a6f00121f04503908b1ada286c03ac4c100f501260048a07137e0b3c3498cd8802700ac00988b1142600245308a5d018e1f62009c00900560134347800b0af601d40fe8a6f123a42a44ea81f91e6647c466b8e67036e0a7413188a9111222840098ef1069618b43f4874f050a1c5c0248ce680eb22c4015804d012201d43ec404980920f2203acf330d1e1c5c3918765050a2e3c31489c71606335c5e6809d0d8e0a7443d888911ae3bc4009875f00ea0f2459b811d16b5024600488b100561a3c84587e9013a02441be87af0ffa2cac328409180121d3c04840a180121fa43a789d902ae1a3c005857b01420df417d87af0cbe22744528fee81430024048ca1b0e2e0a12040c623012100ae015808104de29c2048cd250bce1c5c16240818d1e01e62b8863318e22cac3fe809d0ca100c60bf85ae805700ac00482b2805700ac00487aa805700ac6928009005601340ab89d91d3e0df433d87af0f62110c32480c100121a3c00586230f82281c1238bbd0a2d00ae026868f00f21f0401580810e4a1c8c4008031042e02444e282470702179c12740918e4a2004391829d111221ec0fc8f9d00e902060048e9f1f36281a03cc009160e055a03ac1f91cce0b8412881af045d01ce2968650809b27a402680091a0627c2026c9e1001201343e089f313e21f644f689dd0d1e1c5c3b2828513be2efc027c3d91f1a075a026c009059901162b88b1518e21ff47dc82c10ca1002e005804d0642011425884330012106c2038b290671011600a800b009a011420383fb064210cc004841b08fa40b47998091036e1f04227856905fa1ed4297866b0ef90116004804d0642106c0058433080e0fec23e80910e321f5c816820d008a14f409b404d8012002c026804f149634ac19c85e70191013e004804f0171016e2b580ae809f002c02680a9009e016c19c856b0bda0b7c798884d1e66193a02dc009024e1122027c009001602a402682df14de29a432e8bcf009e429445f8f310f6a0c0c1b680a0809f0024537892505be01cc19c8078809b1a3c02689e5010200240268a4b148627940058a47144209944868c230bf6179c2fe833900062934799803b1f32085c08787c113f600c4175404d801601340048a61083229748168c530122013c3de8a62809f3e646fb80751331013600a804f1f8a0ce4027800b0152016c0268224809f002c054804f06ae02da027c00900160a945378925015201cc19c804e80e7153c2b585e31b661614327858f1e6e2072027c00b01520134039804e815300244f88fa913d902061ab8e1880f3002416f884d10de29bc53b8a6920ca1fac08887e90cba2f3c81781a30a5605bc11589270c4101d63c287c113fd013e005822500b602da026c00b09321a3c3e0804d00b63ccc15f80a905d101360048b2714de29dc503825701c5002e0058039880e00245ed841a8043047c7ad40198f82020400c400b801200844f28a4b0006283c00580750059002e0108a43001628c45108009149627947998cd7121a47c41318003141e1b140878c33088e007c18b40218012)))) (q (q (ReplayFast.packedGroup 6 0xfac05e85cf0216071c309814304b61a1a055c01f01020194000802d0bbe0114055408180ca0004016801f0bbe1bac05f8937010102fe39685df0dd60bdc4b6805103aa0b9c02280dd126e030c11987830242033405f40dd8bbe01142ef86eb126e022a05fc02318c201c4247902b0471022e0018152808b146405f86eb05ee1cb471f85d70d0e022c236902b01ba083c0cc81df051e05542e780e701e1007e03285df06c600b4000800b008a041c4e080c9137223c44db87d9003e0522022c045013e29ac51f800318f202e450e404586c60ca4022812f821a02840828074808b1e0c001812f142a28dc02280b8825f0ca4092815b017104963148a0d020b150408241078dee0dda078c72d0b9e1e9a06bccd719a61562032c01b00c902be00180d680d301a44f240818102027a055c6eb0e5a04bc71f40a98d761ae44e5408b8dd63302040c00314390196078808100ca003c8f987db13c217dc034406580ca09bc0838065010205bc05440818f06020404f80ab0116033406140ab820e019404580ab015d022e0328107015e041c03182f70115020604080f1820e02bc03240d58bce188c3f4809d1bee093c32840af816a253c71d408180ca02bc137810705ee1b4c04080ab8eca1cb414280ab1c7502be17b8065020e018c045c6d30eca057a032c107015e0354458808b000e029420380df0e5a03442fb80650ad6188c56b40998652055c2b581508117022c51780af02ee022e057817d015e03544588099020e049404580f0824b02bc06a88b117b60266083878313ca030c4868a45141e273435d8cd71c22060c4fd9127024a091c0fa849d069606dc04c88650bf609543eb90530236070a0c1c32902b6055a0c0c5f7058905fe39682f701a217dc375811f0589035605780d502fb371c04f40d5815e03540bbca21024e003a034c0690185055e396806481ab02bc0ab810f020e022e3c1872d019a019606a80650e9e3fa43f48481011503561d580d482af02bc0a9815702e7279409380ca82af0bfc00180a1021a1cec0614153941e049c02e40af815e0294057810707f6054c45880df000e047c0704153814a053e0ab814e815f054c5178153015e22c40838a0b02df036c146874f0ed61fa43f5861d0c460f4c17880b700ca3ce20a9c0af020e054c53590cf0e5a31d451f816d98f202e20a9c0af1162041c0b58153017105ae3148901142a271c3f6809d16a61cb463a8a0d0a820b6c310415b8c46179c58a809d0e09054e31180e18fd232e43a78d6f042a0eac6c240af82b6054c08383ef01b61bac3968e3f0d0e02bc66085d708da083c2e7807101c205520b0cbcd0e9e0a320afc72d0179054e0a983ee82b7041c37582a682a7054c08340bf8dd609c466085d72056037405f868502b611b40cc41578dd638fc2368fe882a70bdc375872d1c7e33042eb846d1692066407081550b9e02f2089c113017d041e00e83210066041c21980d104fa0ce2083c01b0067007401980a4818f3ccc8f882d48067007419080330962047c00380d108663ccc23e91f119ae085c08381528067007408f800706420344005803302be037c0ab80d10e2e031c3b285e70ae20b24386415f800e35b40a9c7c1089d00ce068838d0066054c0abcd250171054e068847d003f335c1c9801f0171053e0f880d0803f188c708809d003d00260048292829b00241c441498012152a0a2c0090a09050600482ee827f0024143413980123c2209bc009089104d60048dd4826700244374131801210fa095c009214904a600484aa82470024222403b801200ea08ec0091b81044600490aa821b0024845410980121fe2081c00919650406004916881fb00247d940f5801204c2078c009214103960048d4c81c7002449240db801210a2069c009140d0346004841a819700244f840c9801226fa061c009149503060048a6e81430024534409f801229da03ac009147901ae00483cc80cf0024530405f8012276202ec0091435007e31187ed0e461c942f3805f003e22cc1c08cd5033603040a840338012081200fc72504a50076004801d14c2007c52e8033067200ac48a89e918a6200415188630006179c026c8f316e236fc5af4033803a004400f867f14b500c601987b4803f00745128009003a29844f4800b0006284c58380b8803b0024008801d0672007c53485e71846006c532401f8012007c32e801d0afa0ce42b880310f69007e3568011003e213400e857d06721ab4400865d1e66000c8f8827d04c60a7444187bf009a280c3d984fb03e6089c68e833703c20b0413d401f803600760048011003a007c5348d0314c9007e0048011003a1124005857b1d5a3cbc004844905be19744268f651e66335c2ac80670a8201aa00ec011003a289c00e80110d5a21345178009145a1ab432e91d70f063ccc7b28cd702e6156200ec011003a0174356884d1e66027c0508cd723e20a7446b81b704c61ab432e878300ea1ed457e81e7003d0286356865d1e6600444268f6523ae335c2ac862f1d6a1fb40cf80a0818315dc2f384d70b9102e67f480b78a3e1cc40b140b18bce0542050c7830cb2336c14c409f803a01743568011109a1e0c04b89f28117187404540978d5a19748eb8f651e66199c66b85590127017c75a85411172406a02ec01d002229ac00889eb123218a466b91f11e66) (q (ReplayFast.packedGroup 6 0x28945058a2f00231ab4005cf3301ad000e18780018002029400089e1002200040168015145200ac00e89f7001628bc3de80028057000400180151452241419c87c1145e02544fb401d8f82000e00080a5000200bc27f80030afa0ce400a800f144e28a448289f705fa00ac6a28c5304c6007402d8a20803b000c2be8001001e0054514802f09fe289c62989f705fa351419c85330056241400e86690ae200a40268a1f139200c42ee89ae805f1efc00140118002003a001c015026e000400a83448003000c00087c1000600043df80108043329c003400380420ce40018b0701a1009e56283f08043000c0688027080e17dc0088015000e10cc08f87c1089e00848168282804f000c0038bcd0006009c01984a30e9e0eac7f48ab51df611b44b540278006001c5e680030066004408f80070f82113c6b680df0db21d3c41b8fe88023000c00a84b080170bf46a28c53004e1e141238064800701cc005802f0002004400180d3002a030406580e3026e043466a8f990f0a1fa41ac874f15f2022c03a8b611d9213dc053811501fe2b1402485750db20cd402f408b8d1e126403180c3029a39941744003800601ce3de800a8007000c01780008007005409b800b0022000c47c89ed0cce335c04e812713ca018c4f18b611d6a014e62980688007002c001802f002a009400881370d1e022c031807318a63e64029809508b627e404e847a80e7005450189bb034e0bf47c9824719b201cc3f4408b802a04dc04584c480a726c43148052800700540058137022a000c0178015004e004404c8063055e025c04a80b081330264045c09500c3049c4fd402f8f82002a001c015001604dc3e08027022a022c1258003012a27e436580608007005409b81150016004400187c11406026450b81a719aa00bc1cd85e1035a1d8a045c0150016004409b80630156022a04ac785048e0252058c9c513f2155411f81671be6068c04a4097802a280c4ea8cd705fa07d466a8f93079217ec12e824f078502566298cd700d33e641c08ee5042d019631b802b05c901864fc8555047e078c0b3404d8446149c3da87530a9a0cea014c5330959009e0138029162500c617e82170d660134030400b806201a4069800b01920194154833880c30a74131887500c101a63df803100c901860ff83f7071501361138d1d067603ec26c403180c213d419c80310bce01a413a800319ae314c692871f0546218c026406980c20ce40058031002a0c2a030c015026e394c00a8137001600c41a1827519ae01846298f99194e28044dc86290f0a335430b85fb07e5018600a827514ca280c4dd81a71c220bf407f8cd5158a12542e3833a80631efc00a81370062394a028c127148d00c600a800b05ae005409b8031002a000c194815b003a329c50a8bcd024e1d3c04b8ea080630074194800b002a000c0ad8a17034e2c6404e87e9024e1c140308ea10bc216fa005c00b00a2038c06580a100be177c03480d305fa088c872833b033e019419c857115ea00c2034c7bf002a0114028c00b00a2045410c8015026e0054729809500d2329c50089d305fa1e146a281f519aa3e6477283f280d3025400a8a65123a280c4ea86bb05fa088c87281f51a8a0f841ef843907860e0412e821680a31efc0058015026e01442ef8e5280a3005409b8051022a01a404c8ca7015f049c5224099802a04240d386fe80d304540ce801d179a1d3c04b4051802a04dc005916b194e439a005c00b000200743348069067213d404c80a101a60bf402880af02ea043a057c3390bba04fa02dc5ed157e016a04cc21900d10146028833880d30fbc005c7bf0015014602880a100ba0bfc30f85710f6a21c432e807500ce05c42ee80c280a3005404c80af0de201442ee840d00d10266001877f1425002e00a81371ca6019404c83930016005409b8329022a06745e6874f1632025c160810f0bee1c12055c127021d02660058015026e0ca408a80990bba022a04cc003024a2852005c015026e0ca408a800b00ca000c0ad909d163218a45e68cb9013a1bfc3a780610bc20594076848f01ca110406c853f0489025e7f487370103147c2368481186e146a032c015008b04dc00fc133021a1fa200ac065002a006c032801f07f6001c02283f106be121c0528081029e02aa040c3fb00ca0e34000800b014a03440018080808b007c0528097003e047c1c6800700ca000404c8417008a22c406f80e117ea101a022c0450155026604b801f071a001c0688065000202c445880df04e231d420385f7013102c600385dd015705fc2034097822a007c1c6847d01a2002c1908097082e02ac052806500020ca41b4824b116205b406f40ab818e223204bc0a50016001c06880650002041c458808181be0ca405c85710161007e03283510f0600b400f88f913e627ac333808113d2025c07989a905ee1bac055805513c609cc24186b90a82336c10d87ed01f21a6404e857e8157019400f89eb012e1e0c4f9808113d203cc37582a70196049c08b40978cce27cc03280010652045404b810513c5025e3c189f3010227a4374837902e5020606588f9012d007e032802d00020ca41b1801f010227044dc8629015604144d840ab8c5201941b180c90bbe1bac17b872d18ea060408b408180ca0d44000802d0bbe007c0408045091602ac39686eb05ee) (ReplayFast.packedGroup 6 0x1cc42408d7f0046173c090810b04790166000834115c203dc3ec87170045012e000803d065200441a8805914d6298c50e865d0d5a335c799807d009627042128129149a41fc2d1859317ad01f600080031252092c08a804306ce28fc4468bbb042d0166000803d00220d44027804b00e601b4037873109021134696404b80022b8428f804b082a082c259404b80022b8428f82f708ce166c192804b0466021427085b4809f0004001824b0652004408a804306ce020c445888d111e21b4426804f02a6334c66b81c3166e09741a582170a6e3ccc52d404f8002010c1a08ae10772080c28f87d909661c5c76d8d2c808f334c66b89b911e226dc70881e4805b2114016401180221ef4023804f0182027c02e8f010132034c07e830517d237847c68b2f057601f44318883162a0c141cb81db04f20164056404f808e027c023878300ba004434787c1009e034a023c0110f7a2c1c02380110f8210145178b4d00221f04023808f0fd635d43a7861d0e1e02c4150811d0a71022e00086d91e09011e00887bd169a0264023808b026e1f6c080812315320f64182874f1cd5022e583808a8147067409b408b80221f6438b808a80c70004570851f056e166c07481b4808f011c03180110da6029c3b280b51c7638fc09080a309221a9a04eca0d141e1ffc509404780221ef40318047044a027404c80b3017e02a43ec40bf9616132a059c0110d1e29c405f8a16808f026400887bd0f060274008868f008e035469285e70c3e335c8f88929143a28243928c3d0caa0c1409e864a813b02740578b4d016502fe0278a0281670ce404e80110f8202cc05ec137007602e65b780608167000400b8010816304440d28159217e057204ec09d00220ce43e08cac813b2d3400080110eca1c342408ae081371b7c37e40978002026c045c001002f005c570404f860a013a031c0110f7a025c00880b10f821014031808b13ee2cec5148a2f165e02743c28cd302f22882058c08b012e02be5128d03145102765058097812e1ef400840978002027429080968157168c186836c813b000400880971dee0d1a04bc08b015602bc04c803b013a025a057c0990022022c0318137040e1f6457f871912ed005e037851f002d02ae00080110f8201da054caff0e3214a453140a791de0002045c01b011632b404cc7c10021022e00080110dba02643e080770116025c04e83f9014d01860308a08814f1b743b280b51c761cb471f8187014613242548140813b02745318a09149a04a42128260813b103c03040998002004436e80630f8201dc012808b012e026407f840f14c6335c5bf821b0eca09bc3538d7323e211e410e85ab0be6167204cc0010022018c3e08077004a1b7404580970f0612643478a0913fe116c799829723e2335c04e856f042e2cdc2968877110e16b4170843b02362714363874a812f27045b789aa811728744d6862913ea1fa45628cd90e9e11e413f8cfa80eb27ec182811880230044045807501920ce43df82a901a500a61828028811701d400780750142004419c808b027d025600080e90459024e7e28a46811b3f14507408b80021efc03b40758432004200fc209003e31e413e8a64803f09f451c40138b36119481540118022004c0074011802628bc0098a27002600448338ca7034d00460098a2f0026004400f80db00e901ee5b2800080eb000483a8bcd0e2e1d3c5b2870f0e1a01ec82e86e91831007e0098a2f0022004c06d81608027004c04f801f00ea04cc63840758026007c3c180750186033404f40758026027c00f86230022022c2b88102803f004c04f8075003d004e009808d026d01fe00085070d1608441cf4013811a004c58c83d901262c1c03f409388b63d5203fc001011a00441b5804915c23bec01884810e1a1ce48068bb51ad6145485a807e811b2c1c03a408b80020eec2cc407587de00041b58011007a0194034805709160034019c69f077600ca006c001001a0004570874306d600c42408739201a14542da407395c20002034c3870001019600083bb0e862b84236851f18ea12ca02dc14713a901360548a370da2274a024c3bb000100ce0008ae1006301bc77d84811a5900be2308000802700440a98001142a18a46018a17007a05aa008c011001e00445178011144a004451386ad1e66213406b8a0b00230044050805d013e019c32e801301a60c1411087b48027004403380a10cba027c02e80e3005e030c09587b50b461ab432e91d7061a1ff43c985370326004a017c01100ce0284356865d013e475c015c00100ba027c66980a10a6e0eec033865d01c604340a28845005615c469f87b50b461214059402b80020dac017401180220fba00ec6290d8500465838001077600445098a6314b62f343a7875b0eba3d2c4228cd70fb6334c2fd899905220232008c02b002229ac057801d123214a403c401d80020dac6698f33077624643148cd7013a01a45328845005d0046001802b0cba1ab44268f33002200c42128a4d0b461ed4802902d061a06dc1b68afd01d622b42e0801d120500c6008800106d60eec09b8845160e00be570802d8002147c01640118d5a2134008802b8652427450a8a1d0f0619743568f651e6644848eb802a805b12042da8550805724043148b1919ae024c310401d8ad617b47e185a3018a033a00aca27120a))) (q (q (ReplayFast.packedGroup 6 0x7c021800b0002000c00d800c8007001401180010d52000c6868030801700fc002800100160134001867d0061002e03d80058002002c002801d00261f6a005c00100ce1ab4050400580020b7c00d83ef00020b7c7a780830016000c00b80db00021aa4001803108ce1cc42af87a30b9e001401d804102250016001803109c630e428d4001803e086400f801500220004583800f001600dc0b48035000603bc0118031090212940024015802200040078003001605a4011803108da2d3a008c025000200640058011002a000c019802b1df600f4038869d010100660058a2f00160d1400c8025801628ba00cc12700162884000872d0016003c63a8025000201ec0078a2f144e27244d78a1f0906211c27c40018002007a008c7c1002100060018029000202ba008c00f145e26bc04489f68003000400580470021000600180190eca002c02287c10096003c001870d03de000401d84e30061011602280190f061a3c03c826e80331f640058a250016438c00d801880971cc4018401980163f0400580190021011e7e28a208033003c51789af0112003c0018393145e26bc5128a271e4e40bc00c4045800602dc018400f801e007a006c00d00b5003e0078043800600c43ec87db0bc2179c021848102ca0012021c7170121003e5838339001e00fe0058fc0801f006c00740018722000201ec525000100ee0428000806b32a40004033875e0002018cde5000100be1b5800080570ec40004029874e0002011c2110001003e005800f001628bc00881150339007e005800e802f0004101841c8027106435680f4802300040018de50fb61cc42f08162801700041d380038022000c00b800b0f7e00da005c011002e002c00b800f0002004c2638023002e2882005c00b0da9004e00b800f002628a45128719002e003c0dd8002803b29143568a42802f005c0018011003a007a011c0031f8a0ce200fc7bf0079007610c8002802f000400183390022002c00e801f0056008c2b585ed002e08442c284431a75007e00e80030672007c0148001018615ac10885e315c21cdc7264029803e022c00080130086000c005801d003e084419c8093011a00a422185210d1500a62b8802f1ede2cec4fd8029148900be73f8a30803f002c0018339003e017403380d3060a32643de80a0803f000c3de8001008600740058003067202742b88fc500e90076017801780061ef400580110026005c01582f521ae1c6400887d90055005e000801300060ce4021801f027e0282009c01b0005002e3df8003800632b43e0800b00063f02006c6b32041000e006800300160044009817b037a00f400e80311676005a018cd8313990076501835b13a9004e3e0800b008a1f040008013001a002c09b804915c213c40288b3b003a054c77d8529037d007628e800b026e003459d8b190fb21f6c390810119ae0f3a00bcf9919a60802009c011001a002c01d800300be1f0409b8d2b0c52049c0a2400d80060044006800b1b1a00cc3e08b2d06ca02ea006c00300160044009800100220d44005800d01d2403408a80a3002e00045718062802f00040058003008e00341cf8049169a141a006c00b000600440068013807a04e43e080a0801b002c0018011008e0abc09b800d0f8205ec66b8cd3002602fc78080528027069c787400d822a002c00180a3026e427402c8b6f1509000e001808b00020034001804b0026021c58380168027002c05e804a801b1f04001c00b026e43f40008003001604dc0088351001a004c0248ae1082a007434f8bcd02662c1c018401d88da00d403f40138002000c006800b00aa04dc1a4812d179a105409987db024e178469582b715c10036000800b026e003431481450fb6049c2f08d2b15c2119c0d9400d8c462c1c0a240038002002c09b824b022a010c0098003098e00fc0308b19003a0f640064003801604dc001804a807f028407e8130802700040058043022a04dc1948013098e04bc5e68bdb1d41004e00083290016010c08a8137025e0674027400b802632b401f8013002200f4005817b00ae017e0de80b90079015e58380968097019404f403f8016026c000403d80be0d6c069402b81a60d7406440138f82002e0058cad0016003c005802b145e004c00ac1271441004e000801102d20d440748341055604d40358185002a02548068057002604ea015c00b001e002c03d80148017000400580a10022012c064836500be00f4033865d06ba027c07187831c2200ac01f80c28057000400580a1013e004402580c906ba034c1b2805f007a3844015404b8016027c025806581fa027c08687ec80970ca4005804b022a04bc04f404b8f0601a400080a100ce197403b8329013e038c02380c31c2200fe086803f1631011e19880008067276c1b289c0804727ec1ae89b28017002c1f740038002000c00e8e110022045403b8083109a003466b853719a60d2c1e1888b04ba0d9c1e4830507b23b1a006c0110c52049450687ed065a336a005cb070022012c00589db06ca27040068a1d14d6276c66b801106ca270453180590cba07b42128a4d20fe02ac3da400b800200441a8800b00ca00cc025800b001b0194034848b00ae0032005c04b00223d3c426802300da054c023836513a6002c4e8406d800200441a883bb005b00b4039402380220d44039806d00de) (ReplayFast.packedGroup 2 0x125420385ed0e421c7c7f1866502962d7a008c0010ae2025408f80268013002c001800106421c6400680090671003e3df800d8002002c010838c8017002c00084328017006c00080a500162c1c001400b80520004005844f01be2dbc003400b8016000401c400b805e01240164005800211f2001c0d10003)) (q (ReplayFast.packedGroup 1 0x1c001800101be1f045b7844e800700040528001001a0ce41c6800f001208d40008339089e004419c80290002000c06f823b1a4a0004002800b0006) (ReplayFast.packedGroup 0 0x43de80028003000405280290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469306 : (runProg 6 (evenMask 217) (s2469306,get4 s2469306 0) p2469306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1481 94)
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
  have good : Claims4 f s2469306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3257,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z872,Z4071,Z872,Z872⟩,Z1575,Z2348⟩,⟨⟨(R u71 Z302 71),Z3521,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1035,Z1752,Z2583⟩,⟨⟨(R u43 Z490 43),Z3911,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1225 57),(R u6 Z1923 6),Z2697⟩,⟨⟨(R u70 Z668 70),(R Z3990 u32 32),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2126,Z2857⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,(R Z4091 u32 32),Z905,Z905⟩,(R u94 Z1628 94),(R u48 Z2384 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u94 (R u70 Z1091 70) 94),(R (R Z1820 u44 44) u164 164),(R u123 Z2638 123)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3933,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u94 Z1306 94),(R u7 Z1965 7),Z2768⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u94 Z1462 94),(R u43 Z2183 43),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z4114,Z945,Z945⟩,(R (R Z1687 u105 105) u113 113),Z2424⟩,⟨⟨Z421,Z3756,Z421,Z421⟩,(R u7 Z1130 7),Z1841,Z2659⟩,⟨⟨Z577,Z3951,Z577,Z577⟩,Z1354,(R u71 Z2003 71),Z2791⟩,⟨⟨(R u48 Z752 48),Z4031,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u94 Z1523 94),Z2283,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3445,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z4151,Z985,Z985⟩,Z1724,(R u57 Z2497 57)⟩,⟨⟨Z454,Z3895,Z454,Z454⟩,(R Z1187 u32 32),Z1883,Z2681⟩,⟨⟨Z618,Z3973,Z618,Z618⟩,Z1390,(R Z2059 u112 112),(R Z2830 u53 53)⟩,⟨⟨(R Z814 u145 145),(R Z4050 u32 32),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1553,Z2329,(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3294,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4076,Z878,Z878⟩,Z1581,Z2362⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u117 Z1043 117),Z1769,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z503,Z3915,Z503,Z503⟩,(R u57 Z1232 57),(R u70 Z1938 70),(R u117 Z2736 117)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3994,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1420,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3323,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,(R Z4098 u32 32),Z916,Z916⟩,(R u1 Z1644 1),(R u48 (R u43 Z2388 43) 48)⟩,⟨⟨(R u1 Z373 1),Z3645,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),Z1826,Z2647⟩,⟨⟨Z557,Z3937,Z557,Z557⟩,Z1322,(R u7 Z1974 7),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u94 Z1509 94),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z2909⟩⟩,⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨Z950,Z4120,Z950,Z950⟩,Z1698,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z428,Z3811,Z428,Z428⟩,(R u71 Z1146 71),Z1846,Z2663⟩,⟨⟨Z586,Z3955,Z586,Z586⟩,(R u123 Z1366 123),(R u48 Z2013 48),Z2796⟩,⟨⟨Z777,(R Z4035 u32 32),Z777,Z777⟩,(R u94 Z1529 94),(R (R Z2300 u61 61) u173 173),(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3471,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z993,Z4156,Z993,Z993⟩,Z1731,Z2541⟩,⟨⟨Z463,Z3899,Z463,Z463⟩,Z1193,(R u117 Z1890 117),Z2685⟩,⟨⟨(R Z627 u69 69),Z3977,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1400 u32 32),(R u57 (R u43 Z2067 43) 57),(R u117 Z2835 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4056,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1559 u32 32),(R u48 Z2333 48),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z4081,Z886,Z886⟩,(R u94 Z1615 94),Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3606,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1057,(R Z1794 u107 107),Z2606⟩,⟨⟨(R Z525 u107 107),Z3921,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1271,(R u70 Z1946 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4002,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1426,Z2158,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4102,Z925,Z925⟩,(R u1 Z1653 1),(R u43 Z2393 43)⟩,⟨⟨(R u1 Z383 1),Z3665,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,Z1831,Z2651⟩,⟨⟨Z562,Z3942,Z562,Z562⟩,Z1334,(R u71 Z1988 71),(R u117 Z2782 117)⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u94 Z1513 94),Z2264,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z187,Z3413,Z187,Z187⟩,⟨(R Z973 u148 148),Z4134,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1707,(R u48 Z2450 48)⟩,⟨⟨Z437,Z3818,Z437,Z437⟩,(R u71 Z1153 71),Z1850,Z2667⟩,⟨⟨(R Z601 u5 5),Z3961,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,Z2023,Z2811⟩,⟨⟨Z792,Z4041,Z792,Z792⟩,(R u94 Z1533 94),Z2306,Z3095⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3488,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4164,Z1001,Z1001⟩,Z1742,Z2551⟩,⟨⟨Z472,Z3903,Z472,Z472⟩,Z1200,Z1905,Z2689⟩,⟨⟨(R u6 Z638 6),Z3982,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,(R u57 (R u43 Z2076 43) 57),Z2839⟩,⟨⟨Z852,Z4061,Z852,Z852⟩,Z1564,Z2337,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3313 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z4087,Z896,Z896⟩,Z1620,(R Z2379 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3611,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1073 6),Z1799,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z529,Z3927,Z529,Z529⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),(R u70 Z1951 70),Z2764⟩,⟨⟨(R u7 Z697 7),Z4008,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R Z1451 u30 30) u61 61) u157 157),(R (R Z2167 u105 105) u122 122),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4109,Z931,Z931⟩,(R Z1661 u161 161),Z2398⟩,⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),Z1836,Z2655⟩,⟨⟨Z569,Z3947,Z569,Z569⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1997 71),(R u117 Z2786 117)⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,(R u94 Z1518 94),(R (R Z2271 u107 107) u112 112),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z4139,Z978,Z978⟩,Z1718,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z448,Z3825,Z448,Z448⟩,Z1163,(R (R Z1876 u5 5) u53 53),Z2677⟩,⟨⟨Z610,Z3967,Z610,Z610⟩,Z1383,Z2038,Z2815⟩,⟨⟨(R u1 Z802 1),Z4046,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1547,(R (R Z2325 u105 105) u125 125),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3501,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1027 u5 5) u53 53),Z1746,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u43 Z478 43),Z3907,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1210,(R u6 Z1915 6),Z2693⟩,⟨⟨(R u6 Z651 6),Z3986,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,(R u57 Z2083 57),(R u117 Z2844 117)⟩,⟨⟨Z860,Z4065,Z860,Z860⟩,Z1569,(R u48 Z2342 48),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3261 u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,Z4073,Z873,Z873⟩,Z1576,Z2354⟩,⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u117 Z1037 117),(R u43 Z1754 43),Z2586⟩,⟨⟨(R u43 Z493 43),Z3912,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1226 57),(R u6 Z1924 6),Z2698⟩,⟨⟨(R u70 Z670 70),Z3991,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2135,Z2859⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z907,(R Z4093 u32 32),Z907,Z907⟩,(R u94 Z1629 94),(R u48 Z2385 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3641,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1093 70),(R (R Z1823 u44 44) u164 164),Z2639⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3934,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u94 Z1307 94),(R u7 Z1967 7),Z2770⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R u43 Z2185 43),Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z4116,Z947,Z947⟩,Z1693,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z424,Z3769,Z424,Z424⟩,(R u71 Z1139 71),Z1842,Z2660⟩,⟨⟨Z578,Z3952,Z578,Z578⟩,(R u123 Z1355 123),(R u71 Z2004 71),Z2792⟩,⟨⟨(R Z760 u32 32),Z4032,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u94 Z1525 94),(R (R Z2297 u61 61) u173 173),(R u123 (R Z3050 u107 107) 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z4152,Z986,Z986⟩,Z1725,(R u57 Z2502 57)⟩,⟨⟨Z457,Z3896,Z457,Z457⟩,(R Z1189 u32 32),(R u117 Z1884 117),Z2682⟩,⟨⟨Z619,Z3974,Z619,Z619⟩,Z1391,(R Z2061 u112 112),(R Z2832 u53 53)⟩,⟨⟨(R u65 Z821 65),Z4051,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1555 u32 32),(R u48 Z2330 48),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3297,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,(R Z4077 u32 32),Z880,Z880⟩,Z1584,Z2363⟩,⟨⟨(R u71 Z311 71),Z3581,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u117 Z1045 117),Z1773,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z506,Z3916,Z506,Z506⟩,(R u57 Z1234 57),(R u70 Z1940 70),(R u117 Z2742 117)⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3325,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,(R Z4099 u32 32),Z919,Z919⟩,(R u1 Z1647 1),(R u48 (R u43 Z2389 43) 48)⟩,⟨⟨(R u1 Z377 1),Z3651,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u94 (R u70 Z1100 70) 94),Z1827,Z2648⟩,⟨⟨Z558,Z3938,Z558,Z558⟩,Z1325,(R u7 Z1976 7),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 Z1510 94),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z2910⟩⟩,⟨⟨⟨Z162,Z3388,Z162,Z162⟩,⟨Z951,Z4121,Z951,Z951⟩,Z1701,(R u48 Z2437 48)⟩,⟨⟨Z431,Z3813,Z431,Z431⟩,(R u71 Z1148 71),Z1847,Z2664⟩,⟨⟨Z590,Z3956,Z590,Z590⟩,(R u123 Z1367 123),(R u48 Z2016 48),Z2797⟩,⟨⟨(R Z787 u112 112),Z4036,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u94 Z1530 94),(R (R Z2301 u61 61) u173 173),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4157,Z998,Z998⟩,Z1733,Z2545⟩,⟨⟨Z466,Z3900,Z466,Z466⟩,Z1194,(R u117 Z1892 117),Z2686⟩,⟨⟨(R Z631 u69 69),Z3978,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1402,(R u57 Z2070 57),(R u117 Z2836 117)⟩,⟨⟨Z845,Z4057,Z845,Z845⟩,Z1561,Z2334,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z4083,Z889,Z889⟩,(R u94 Z1616 94),(R Z2376 u112 112)⟩,⟨⟨Z315,Z3608,Z315,Z315⟩,(R u6 Z1063 6),(R Z1796 u107 107),Z2613⟩,⟨⟨(R Z526 u107 107),Z3922,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1272,(R u70 Z1947 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4003,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2161,Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3352,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z4104,Z926,Z926⟩,(R u1 Z1655 1),(R u43 Z2394 43)⟩,⟨⟨(R u1 Z385 1),Z3670,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1116 7),Z1832,Z2652⟩,⟨⟨Z563,Z3944,Z563,Z563⟩,Z1336,(R u71 Z1991 71),(R u117 Z2783 117)⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u94 Z1514 94),Z2265,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z188,Z3415,Z188,Z188⟩,⟨(R Z975 u148 148),Z4136,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1710,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z440,Z3821,Z440,Z440⟩,(R u71 Z1155 71),Z1851,Z2674⟩,⟨⟨(R Z602 u5 5),Z3962,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1377,(R u48 Z2025 48),Z2812⟩,⟨⟨(R u1 Z795 1),Z4042,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2311,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3491,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z4165,Z1002,Z1002⟩,Z1743,Z2560⟩,⟨⟨Z473,Z3904,Z473,Z473⟩,Z1202,(R u6 Z1909 6),Z2690⟩,⟨⟨(R u6 Z642 6),Z3983,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1407,(R u57 (R u43 Z2078 43) 57),Z2840⟩,⟨⟨Z854,Z4062,Z854,Z854⟩,Z1565,Z2339,(R u123 Z3242 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3315 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4088,Z898,Z898⟩,Z1621,(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),Z1800,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z532,Z3928,Z532,Z532⟩,(R (R Z1293 u58 58) u154 154),Z1952,Z2765⟩,⟨⟨(R u7 Z700 7),Z4009,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R (R Z1453 u30 30) u61 61) u157 157),(R (R Z2168 u105 105) u122 122),Z2898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z4110,Z933,Z933⟩,(R u65 Z1670 65),(R u43 Z2399 43)⟩,⟨⟨(R u65 Z399 65),Z3742,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),Z1837,Z2656⟩,⟨⟨Z574,Z3948,Z574,Z574⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1999 71),(R u117 Z2787 117)⟩,⟨⟨Z739,Z4028,Z739,Z739⟩,(R u94 Z1519 94),(R (R Z2272 u107 107) u112 112),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z4147,Z980,Z980⟩,Z1720,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1170,Z1879,Z2678⟩,⟨⟨Z612,Z3968,Z612,Z612⟩,Z1384,Z2040,Z2823⟩,⟨⟨(R u1 Z804 1),Z4047,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,(R Z2326 u125 125),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3505,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1028 u5 5) u53 53),(R u43 Z1748 43),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z480,Z3908,Z480,Z480⟩,Z1213,(R u6 Z1918 6),Z2694⟩,⟨⟨(R u70 Z661 70),Z3987,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,Z2117,(R u117 Z2845 117)⟩,⟨⟨Z863,Z4066,Z863,Z863⟩,Z1570,(R u48 Z2343 48),(R u123 Z3254 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3291,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z4074,Z875,Z875⟩,Z1578,Z2360⟩,⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u117 Z1039 117),(R u43 Z1760 43),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z495,(R Z3913 u32 32),Z495,Z495⟩,(R u57 Z1229 57),(R u6 Z1925 6),Z2699⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3992,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1418,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2860⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z911,(R Z4095 u32 32),Z911,Z911⟩,Z1638,(R u48 Z2386 48)⟩,⟨⟨Z368,Z3642,Z368,Z368⟩,(R u70 Z1095 70),(R (R Z1824 u44 44) u164 164),(R u123 Z2640 123)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3935,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u94 Z1312 94),(R u7 Z1968 7),Z2771⟩,⟨⟨(R u71 Z714 71),Z4014,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),(R u43 Z2188 43),Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,Z4117,Z948,Z948⟩,Z1695,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z425,Z3773,Z425,Z425⟩,(R u71 Z1142 71),Z1843,Z2661⟩,⟨⟨Z579,(R Z3953 u32 32),Z579,Z579⟩,(R u123 Z1357 123),Z2005,Z2793⟩,⟨⟨Z766,Z4033,Z766,Z766⟩,(R u94 Z1526 94),(R Z2298 u173 173),Z3052⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z4154,Z990,Z990⟩,Z1727,(R u57 Z2503 57)⟩,⟨⟨Z459,Z3897,Z459,Z459⟩,Z1190,(R u117 Z1886 117),Z2683⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,Z1395,(R Z2062 u112 112),(R u117 Z2833 117)⟩,⟨⟨(R u65 Z824 65),Z4052,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1557 u32 32),(R u48 Z2331 48),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3299,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4078,Z882,Z882⟩,Z1586,Z2365⟩,⟨⟨(R u71 Z312 71),Z3582,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u117 Z1048 117),Z1775,(R Z2593 u122 122)⟩,⟨⟨Z512,Z3917,Z512,Z512⟩,(R u57 Z1235 57),(R u70 Z1941 70),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3998,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1424,Z2154,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,(R Z4100 u32 32),Z921,Z921⟩,(R u1 Z1649 1),(R u48 Z2390 48)⟩,⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),Z1828,Z2649⟩,⟨⟨Z560,Z3940,Z560,Z560⟩,Z1328,(R u7 Z1977 7),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 Z1511 94),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z2911⟩⟩,⟨⟨⟨Z163,Z3390,Z163,Z163⟩,⟨Z963,Z4122,Z963,Z963⟩,Z1704,(R u48 Z2439 48)⟩,⟨⟨Z433,Z3816,Z433,Z433⟩,(R u71 Z1150 71),Z1848,Z2665⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,(R u123 Z1368 123),(R u48 Z2019 48),Z2805⟩,⟨⟨(R Z789 u112 112),Z4037,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u94 Z1531 94),(R (R Z2302 u61 61) u173 173),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3473,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4162,Z999,Z999⟩,Z1736,Z2547⟩,⟨⟨Z468,Z3901,Z468,Z468⟩,Z1196,(R u117 Z1895 117),Z2687⟩,⟨⟨Z633,Z3980,Z633,Z633⟩,Z1403,(R u57 Z2072 57),Z2837⟩,⟨⟨Z847,Z4059,Z847,Z847⟩,Z1562,Z2335,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z4084,Z892,Z892⟩,(R u94 Z1617 94),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3609,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1067 6),(R Z1797 u107 107),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z527,Z3925,Z527,Z527⟩,Z1277,(R u70 Z1949 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4004,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,(R (R Z2164 u105 105) u122 122),Z2890⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨Z928,Z4106,Z928,Z928⟩,(R u1 Z1656 1),(R u43 Z2395 43)⟩,⟨⟨(R u1 Z386 1),Z3689,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),Z1833,Z2653⟩,⟨⟨Z567,Z3945,Z567,Z567⟩,Z1339,(R u71 Z1993 71),(R u117 Z2784 117)⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u94 Z1516 94),Z2269,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z189,Z3417,Z189,Z189⟩,⟨(R Z976 u148 148),Z4137,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1715,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z442,Z3823,Z442,Z442⟩,(R u71 Z1156 71),Z1852,Z2675⟩,⟨⟨Z607,Z3965,Z607,Z607⟩,Z1378,(R u48 Z2028 48),Z2813⟩,⟨⟨(R u1 Z798 1),Z4044,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1545,Z2317,Z3158⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3495,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z4166,Z1003,Z1003⟩,Z1744,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z474,Z3905,Z474,Z474⟩,Z1204,(R u6 Z1912 6),Z2691⟩,⟨⟨(R u6 Z644 6),Z3984,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1408,(R u57 (R u43 Z2080 43) 57),Z2841⟩,⟨⟨Z856,Z4063,Z856,Z856⟩,Z1566,(R u48 Z2340 48),(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3316 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z4089,Z900,Z900⟩,(R u94 Z1626 94),Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1086 70),Z1806,(R u123 Z2625 123)⟩,⟨⟨Z538,Z3931,Z538,Z538⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),Z1958,Z2766⟩,⟨⟨(R u7 Z701 7),Z4010,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1454 u61 61) u157 157),(R Z2169 u122 122),Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z4111,Z937,Z937⟩,(R u65 Z1673 65),(R u43 Z2401 43)⟩,⟨⟨(R u65 Z405 65),Z3746,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),Z1839,Z2657⟩,⟨⟨Z575,Z3949,Z575,Z575⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2000 71),(R u117 Z2788 117)⟩,⟨⟨(R u48 Z743 48),Z4029,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u94 Z1520 94),(R (R Z2274 u107 107) u112 112),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3441,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z4149,Z981,Z981⟩,Z1721,(R u57 Z2490 57)⟩,⟨⟨Z451,Z3866,Z451,Z451⟩,Z1176,Z1880,Z2679⟩,⟨⟨Z613,Z3971,Z613,Z613⟩,Z1385,Z2043,Z2824⟩,⟨⟨(R u1 Z806 1),Z4048,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,(R (R Z2327 u105 105) u125 125),Z3198⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1032,Z1749,Z2579⟩,⟨⟨(R u43 Z481 43),Z3909,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1220 57),(R u6 Z1920 6),Z2695⟩,⟨⟨(R u70 Z664 70),Z3988,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,Z2122,(R u117 Z2846 117)⟩,⟨⟨Z866,Z4068,Z866,Z866⟩,Z1571,(R u48 Z2345 48),(R u123 Z3255 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z4075,Z876,Z876⟩,Z1579,Z2361⟩,⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1041,(R u43 Z1763 43),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z501,(R Z3914 u32 32),Z501,Z501⟩,(R u57 Z1231 57),(R u70 Z1935 70),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z674 70),Z3993,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,(R Z4096 u32 32),Z913,Z913⟩,Z1640,(R u48 (R u43 Z2387 43) 48)⟩,⟨⟨(R u1 Z370 1),Z3644,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u94 (R u70 Z1097 70) 94),(R (R Z1825 u44 44) u164 164),(R Z2643 u113 113)⟩,⟨⟨Z555,Z3936,Z555,Z555⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1971 7),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 Z1508 94),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z2908⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨Z949,Z4119,Z949,Z949⟩,Z1696,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z427,Z3810,Z427,Z427⟩,(R u71 Z1144 71),Z1845,Z2662⟩,⟨⟨Z580,(R Z3954 u32 32),Z580,Z580⟩,Z1365,Z2011,Z2794⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,(R u94 Z1528 94),(R (R Z2299 u61 61) u173 173),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3470,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z4155,Z992,Z992⟩,Z1730,(R Z2511 u53 53)⟩,⟨⟨Z460,Z3898,Z460,Z460⟩,Z1191,Z1889,Z2684⟩,⟨⟨Z625,Z3976,Z625,Z625⟩,(R Z1396 u32 32),(R Z2063 u112 112),(R u117 Z2834 117)⟩,⟨⟨(R u65 Z830 65),Z4054,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1558 u32 32),(R u48 Z2332 48),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3301,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4079,Z884,Z884⟩,(R u94 Z1614 94),Z2372⟩,⟨⟨(R u71 Z313 71),Z3586,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1051 u69 69),Z1778,Z2594⟩,⟨⟨(R Z522 u107 107),Z3918,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1269,(R u70 Z1944 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z686,Z4001,Z686,Z686⟩,Z1425,Z2156,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,(R Z4101 u32 32),Z924,Z924⟩,(R u1 Z1650 1),(R u48 Z2392 48)⟩,⟨⟨(R u1 Z382 1),Z3663,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u94 (R u70 Z1103 70) 94),Z1830,Z2650⟩,⟨⟨Z561,Z3941,Z561,Z561⟩,Z1333,(R u7 Z1978 7),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z726 71),(R Z4019 u32 32),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u94 Z1512 94),Z2263,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z164,Z3412,Z164,Z164⟩,⟨(R Z972 u148 148),Z4133,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1705,(R u48 Z2444 48)⟩,⟨⟨Z434,Z3817,Z434,Z434⟩,(R u71 Z1152 71),Z1849,Z2666⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R Z1369 u89 89),(R u48 Z2022 48),Z2806⟩,⟨⟨(R Z791 u112 112),Z4039,(R Z791 u112 112),(R Z791 u112 112)⟩,(R u94 Z1532 94),Z2304,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3475,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4163,Z1000,Z1000⟩,Z1741,Z2548⟩,⟨⟨Z469,Z3902,Z469,Z469⟩,Z1198,(R Z1900 u69 69),Z2688⟩,⟨⟨(R u6 Z635 6),Z3981,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R u57 Z2074 57),Z2838⟩,⟨⟨Z849,Z4060,Z849,Z849⟩,Z1563,Z2336,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3311 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4086,Z894,Z894⟩,Z1618,(R Z2378 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3610,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1069 6),(R Z1798 u107 107),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z528,Z3926,Z528,Z528⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),(R u70 Z1950 70),Z2753⟩,⟨⟨(R u7 Z695 7),Z4007,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R Z1450 u30 30) u61 61) u157 157),(R (R Z2166 u105 105) u122 122),Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4107,Z929,Z929⟩,(R u1 Z1659 1),Z2396⟩,⟨⟨(R Z391 u137 137),Z3690,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1120 7),Z1834,Z2654⟩,⟨⟨Z568,Z3946,Z568,Z568⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1994 71),(R u117 Z2785 117)⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u94 Z1517 94),(R (R Z2270 u107 107) u112 112),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z190,Z3422,Z190,Z190⟩,⟨(R Z977 u148 148),Z4138,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1716,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z443,Z3824,Z443,Z443⟩,Z1158,(R (R Z1875 u5 5) u53 53),Z2676⟩,⟨⟨Z609,Z3966,Z609,Z609⟩,Z1379,Z2034,Z2814⟩,⟨⟨(R u1 Z800 1),Z4045,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1546,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3500,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4167,Z1004,Z1004⟩,Z1745,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z477,Z3906,Z477,Z477⟩,Z1207,(R u6 Z1914 6),Z2692⟩,⟨⟨(R u6 Z648 6),Z3985,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1409,(R u57 Z2081 57),(R u117 Z2843 117)⟩,⟨⟨Z858,(R Z4064 u32 32),Z858,Z858⟩,Z1567,(R u48 Z2341 48),(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,(R Z4090 u32 32),Z902,Z902⟩,(R u94 Z1627 94),(R u48 (R u43 Z2383 43) 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3633,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1089 70),Z1812,(R u123 Z2628 123)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3932,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),(R u7 Z1962 7),Z2767⟩,⟨⟨(R u7 Z703 7),Z4011,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u94 Z1457 94),(R u43 Z2181 43),Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z4112,Z939,Z939⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3749,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),Z1840,Z2658⟩,⟨⟨Z576,Z3950,Z576,Z576⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2002 71),Z2790⟩,⟨⟨(R u48 Z746 48),Z4030,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u94 Z1522 94),Z2276,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z4150,Z984,Z984⟩,Z1722,(R u57 Z2496 57)⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,(R Z1184 u32 32),(R u117 Z1881 117),Z2680⟩,⟨⟨Z616,Z3972,Z616,Z616⟩,Z1389,Z2049,(R Z2829 u53 53)⟩,⟨⟨(R u1 Z811 1),Z4049,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1552,(R (R Z2328 u105 105) u125 125),(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u117 Z1034 117),(R u43 Z1751 43),Z2580⟩,⟨⟨(R u43 Z484 43),Z3910,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1223 57),(R u6 Z1921 6),Z2696⟩,⟨⟨(R u94 (R u70 Z667 70) 94),(R Z3989 u32 32),(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1415,Z2124,(R u117 Z2847 117)⟩,⟨⟨Z868,Z4070,Z868,Z868⟩,Z1572,Z2346,(R u123 Z3256 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469306 ok2469306)
