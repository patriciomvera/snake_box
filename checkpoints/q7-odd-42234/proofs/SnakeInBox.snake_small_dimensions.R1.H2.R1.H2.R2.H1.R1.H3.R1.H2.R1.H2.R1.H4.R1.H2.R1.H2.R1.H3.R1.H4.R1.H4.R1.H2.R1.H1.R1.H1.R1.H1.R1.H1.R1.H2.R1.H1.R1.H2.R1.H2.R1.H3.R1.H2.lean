import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (lf 57727649128487) (lf 1486237360290627659) (lf 16712016041)) (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 14430150867) (lf 17248919761)) (node (node (lf 118208171532435) (lf 14362001425) (lf 118208171532435) (lf 118208171532435)) (lf 105015911211163) (lf 121510733439179) (lf 141304358756543)) (node (node (lf 4228128799) (lf 139652339056726) (lf 4228128799) (lf 4228128799)) (lf 5033730115) (lf 1892579) (lf 3178789))) (node (node (node (lf 73733) (lf 3424615) (lf 73733) (lf 73733)) (lf 8560081976655523119240) (lf 14027432139) (lf 1941613)) (node (node (lf 1812111379) (lf 15301640197) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 119311307530437) (lf 1666398938913718322)) (node (node (lf 119307280490633) (lf 102264782405656) (lf 119307280490633) (lf 119307280490633)) (lf 12685107357) (lf 1135028616763703500) (lf 3227907)) (node (lf 14966841503) (lf 55531042021443) (lf 128108474179749) (lf 3424567))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 5302214727) (lf 15906676909)) (node (node (lf 46731190542357) (lf 11274616839) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973036711958) (lf 1540282755446259734) (lf 8523849851)) (node (node (lf 120407060603027) (lf 136350717116456) (lf 120407060603027) (lf 120407060603027)) (lf 8523341855) (lf 69825364451415) (lf 3195149)) (node (lf 6644097059) (lf 12027664488512300269574) (lf 13208364209916567142438) (lf 3506497))) (node (node (node (lf 1417349) (lf 3441021) (lf 1417349) (lf 1417349)) (lf 8707709976289488486564) (lf 8781650092566125297862) (lf 16040911023)) (node (node (lf 47830433718291) (lf 16643981319) (lf 47830433718291) (lf 47830433718291)) (lf 16711622825) (lf 14564384921) (lf 139104127525053)) (node (node (lf 4093878293) (lf 126456320278586) (lf 4093878293) (lf 4093878293)) (lf 860289795624386718) (lf 1144036915530023070) (lf 3162391)) (node (lf 56628540153895) (lf 14027382921) (lf 136904835916005) (lf 3178833)))) (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (lf 10920940892388331913224) (lf 120410416439491) (lf 15906660555)) (node (node (lf 927837191354318982) (lf 11274616837) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 14698602707) (lf 1153052362330144976)) (node (node (lf 7895918115861830975622) (lf 15301640209) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366643761306) (lf 999920078253867210) (lf 140754602934462)) (node (node (lf 6375596059) (lf 138553095848026) (lf 6375596059) (lf 6375596059)) (lf 97322144410151951708749891) (lf 59930162520133) (lf 3457321))) (node (node (node (lf 1122437) (lf 3195245) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 14027432133) (lf 1639378441399271468)) (node (node (lf 5570224147) (lf 16643981317) (lf 5570224147) (lf 5570224147)) (lf 12416491669) (lf 121510330671253) (lf 25233924200)) (node (node (lf 7969822186296669536392) (lf 125354526933016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980091053) (lf 1135028616360984732) (lf 3350935)) (node (lf 270367) (lf 14295802051) (lf 1044961022799544484) (lf 3359035))) (node (node (node (lf 11342651529) (lf 3375481) (lf 11342651529) (lf 11342651529)) (lf 7315234853) (lf 7449731143) (lf 139104127590573)) (node (node (lf 10268876947) (lf 12482723847) (lf 10268876947) (lf 10268876947)) (lf 105015642742935) (lf 122610110881991) (lf 8523833403)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (lf 69823216705583) (lf 69825364418639) (lf 3326221)) (node (lf 55528357404707) (lf 14430101703) (lf 1071984270166999238) (lf 3490115))) (node (node (node (lf 918828892453732484) (lf 3359103) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 1712335) (lf 16040911055)) (node (node (lf 47832446984211) (lf 17046683655) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 136903762026649) (lf 139104060407996)) (node (node (lf 12684861595) (lf 117661971955796) (lf 12684861595) (lf 12684861595)) (lf 1144019320927797406) (lf 193520355377184) (lf 3375385)) (node (lf 56628540203047) (lf 14564335813) (lf 1908967) (lf 3375445)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222823) (lf 981897982156300482) (lf 16040878251)) (node (node (lf 401425) (lf 12482723845) (lf 401425) (lf 401425)) (lf 11215841098488869093392) (lf 14698569875) (lf 1153052362061512880)) (node (node (lf 1253401) (lf 16643981329) (lf 1253401) (lf 1253401)) (lf 4094124061) (lf 999919527894007962) (lf 17249067261)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (lf 13624729795) (lf 13134568226422340206628) (lf 3260715))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 12550774955) (lf 15906480325) (lf 1941677)) (node (node (lf 14161191059) (lf 17046683653) (lf 14161191059) (lf 14161191059)) (lf 12349374612) (lf 990909030104334484) (lf 25233924200)) (node (node (lf 50031738724379) (lf 139648178307096) (lf 50031738724379) (lf 50031738724379)) (lf 4228341815) (lf 8523604059) (lf 3514795)) (node (lf 88521290514576) (lf 14295867589) (lf 61029942616163) (lf 3178813))) (node (node (node (lf 630801) (lf 3473785) (lf 630801) (lf 630801)) (lf 12684992683) (lf 14966989007) (lf 1648378493358686254)) (node (node (lf 14295408787) (lf 14362001415) (lf 14295408787) (lf 14295408787)) (lf 104465886920854) (lf 999917878962176150) (lf 1711436586065690684)) (node (node (lf 981886983952629915) (lf 126456051843126) (lf 981886983952629915) (lf 981886983952629915)) (lf 96114251522628260181950494) (lf 122610245099679) (lf 3260687)) (node (lf 125905692598437) (lf 127007486173379) (lf 1071984270166769830) (lf 3211591))) (node (node (node (lf 647175) (lf 3473791) (lf 647175) (lf 647175)) (lf 7449468967) (lf 6107603027) (lf 140203773452495)) (node (node (lf 84023517546408279781031942) (lf 11274616849) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178124558541550665770) (lf 12765696389844703002698) (lf 69827243532351)) (node (node (lf 14832378013) (lf 136353669906516) (lf 14832378013) (lf 14832378013)) (lf 4094042145) (lf 6913040483) (lf 3490073)) (node (lf 127005875364007) (lf 1044953874766020804) (lf 15638257833) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 7315497035) (lf 130857723248810)) (node (node (lf 1450129) (lf 14362001413) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 186922681647124) (lf 1007667)) (node (node (lf 1261021641035644936) (lf 17046683665) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8389107757) (lf 139103053766861) (lf 3162371)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (lf 8338874188302428700867) (lf 128108474425541) (lf 3244337))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (lf 3288703019) (lf 5436465227) (lf 16980484301)) (node (node (lf 945840594210685075) (lf 1105937) (lf 945840594210685075) (lf 945840594210685075)) (lf 34638307680279) (lf 52232641372183) (lf 140754200363192)) (node (node (lf 87421711769747) (lf 117659019165736) (lf 87421711769747) (lf 87421711769747)) (lf 4228309039) (lf 6376054815) (lf 3211529)) (node (lf 2885984291) (lf 8412670172895966150788) (lf 61029808136231) (lf 3350935))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (lf 15906250925) (lf 16040714443) (lf 1958095)) (node (node (lf 14295474325) (lf 15301640199) (lf 14295474325) (lf 14295474325)) (lf 101717107875993) (lf 14564384981) (lf 208915598770236)) (node (node (lf 1946378261) (lf 116560715481146) (lf 1946378261) (lf 1946378261)) (lf 140200551866543) (lf 140202699579551) (lf 3195157)) (node (lf 1368103) (lf 14027382981) (lf 57731273498665) (lf 3195211))) (node (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 5839151171) (lf 16040927441)) (node (node (lf 100615985504407) (lf 12482723857) (lf 100615985504407) (lf 100615985504407)) (lf 94905178124557991190806554) (lf 12765696388194831515674) (lf 1720444884831944766)) (node (node (lf 8117414157133615939732) (lf 125358687682646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 175926021586976) (lf 6913024035) (lf 3244315)) (node (lf 1035927981531652230) (lf 1044953874766020744) (lf 16712016101) (lf 3473751))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (lf 10920940892388331929636) (lf 13893214411) (lf 1908905)) (node (node (lf 1433759) (lf 1187973) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 14698586323) (lf 17248919729)) (node (node (lf 118209782145171) (lf 14362484822) (lf 118209782145171) (lf 118209782145171)) (lf 104466222637226) (lf 121510733439131) (lf 140203773386943)) (node (node (lf 6375612447) (lf 125358956118106) (lf 6375612447) (lf 6375612447)) (lf 5570601027) (lf 15504007363) (lf 3227941))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (lf 8560118005452542083208) (lf 13758980293) (lf 68726792429645)) (node (node (lf 3422724115) (lf 15301910628) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 117112149942421) (lf 1859795)) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16980091067) (lf 995415378645057692) (lf 3260675)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 130307497435301) (lf 3473719))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 6375989323) (lf 16980484301)) (node (node (lf 10182728842672787832836) (lf 11275395112) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1396146124410372118) (lf 12617996332616565440534) (lf 8389615707)) (node (node (lf 120409073885339) (lf 138549740404776) (lf 120409073885339) (lf 120409073885339)) (lf 34638576148527) (lf 52232909938719) (lf 3244301)) (node (lf 87650737709102135901454371) (lf 12027736546106338197510) (lf 128108608643271) (lf 3522881))) (node (node (node (lf 1417373) (lf 3473789) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 1712209) (lf 17114718415)) (node (node (lf 30238650343447) (lf 16644104312) (lf 30238650343447) (lf 30238650343447)) (lf 16711622809) (lf 136903762043033) (lf 140754468831452)) (node (node (lf 10478020867438799962132) (lf 136351925076026) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1144019321196298414) (lf 1144036915261587614) (lf 3211543)) (node (lf 30239724199971) (lf 15638143175) (lf 15638257893) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (lf 97318121824421) (lf 13893198019) (lf 15906660523)) (node (node (lf 1187857) (lf 11275378728) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 14430134467) (lf 1153052362330144944)) (node (node (lf 7896026202252887867526) (lf 15302008932) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 104466155389082) (lf 999920078253867162) (lf 1153061708313116862)) (node (node (lf 4228112407) (lf 139652607492186) (lf 4228112407) (lf 4228112407)) (lf 13356277955) (lf 59930430971973) (lf 3522857))) (node (node (node (lf 1220741) (lf 3309933) (lf 1220741) (lf 1220741)) (lf 32438747504683) (lf 14832771277) (lf 1941733)) (node (node (lf 3422773267) (lf 16644087928) (lf 3422773267) (lf 3422773267)) (lf 12684927125) (lf 990910679573217476) (lf 25233924200)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091037) (lf 1826911) (lf 3416479)) (node (lf 2214830105) (lf 15369543875) (lf 1062975421309026468) (lf 3391803))) (node (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 7449862223) (lf 1957999)) (node (node (lf 117108257235091) (lf 12483354682) (lf 117108257235091) (lf 117108257235091)) (lf 104465954168998) (lf 122610110881943) (lf 8255135803)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 69823216705567) (lf 69825364418591) (lf 3162383)) (node (lf 55528357437477) (lf 15503843527) (lf 1071984270166999206) (lf 3195205))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 7449485359) (lf 1712333) (lf 16040911023)) (node (node (lf 47832447049751) (lf 17046757502) (lf 47832447049751) (lf 47832447049751)) (lf 33539064487963) (lf 16711884953) (lf 2089087)) (node (node (lf 14832345243) (lf 119860995244116) (lf 14832345243) (lf 14832345243)) (lf 4228358193) (lf 193520355377184) (lf 3408153)) (node (lf 100617059377319) (lf 15638077637) (lf 15638257833) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 1679437) (lf 16040681643)) (node (node (lf 663569) (lf 12483338298) (lf 663569) (lf 663569)) (lf 11879702701) (lf 1744981) (lf 1153051262549885104)) (node (node (lf 18143619768341) (lf 16644186232) (lf 18143619768341) (lf 18143619768341)) (lf 8389107771) (lf 121510733455565) (lf 17249067257)) (node (node (lf 12819112095) (lf 139653278580836) (lf 12819112095) (lf 12819112095)) (lf 14161600707) (lf 13134550210374361710628) (lf 3309867))) (node (node (node (lf 73735) (lf 3244399) (lf 73735) (lf 73735)) (lf 12550791339) (lf 15906611405) (lf 16980484325)) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (lf 12617810068) (lf 990910679573102740) (lf 141303956054201)) (node (node (lf 50031738707987) (lf 100066832859176) (lf 50031738707987) (lf 50031738707987)) (lf 4228341807) (lf 6376087583) (lf 3547567)) (node (lf 88521290481808) (lf 15369609413) (lf 61029942616135) (lf 3244349))) (node (node (node (lf 630813) (lf 3506553) (lf 630813) (lf 630813)) (lf 15906218155) (lf 16040730831) (lf 1648386740299874350)) (node (node (lf 10537345173) (lf 14362402902) (lf 10537345173) (lf 10537345173)) (lf 12416639145) (lf 972895731106496662) (lf 208915598884924)) (node (node (lf 981886983818403986) (lf 136351656640566) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911309487) (lf 140202699612367) (lf 3293455)) (node (lf 15369314469) (lf 127008023044291) (lf 1071983720075411622) (lf 3227975))) (node (node (node (lf 647199) (lf 3506559) (lf 647199) (lf 647199)) (lf 7449600047) (lf 5704933443) (lf 140203773452463)) (node (node (lf 87421443301523) (lf 11275477032) (lf 87421443301523) (lf 87421443301523)) (lf 94905178124558541550665754) (lf 12765570287405265141786) (lf 69826438225983)) (node (node (lf 12684861589) (lf 138552693194836) (lf 12684861589) (lf 12684861589)) (lf 175926021685296) (lf 6778806339) (lf 3522841)) (node (lf 819750800968704134) (lf 972891882010476680) (lf 16712016101) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 5436448837) (lf 130857723052202)) (node (node (lf 1712273) (lf 14362386518) (lf 1712273) (lf 1712273)) (lf 3959873587) (lf 1531270608053633044) (lf 811091)) (node (node (lf 1261025489527685128) (lf 17046839422) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8389107741) (lf 139103053766813) (lf 3187075)) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (lf 1613893) (lf 130307497681093) (lf 3309873))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 5436465223) (lf 16980484269)) (node (node (lf 1220629) (lf 1187975) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 1540282755446358086) (lf 140754200232120)) (node (node (lf 102815008792731) (lf 119858042454056) (lf 102815008792731) (lf 102815008792731)) (lf 4228309023) (lf 8523604047) (lf 3227913)) (node (lf 3422855203) (lf 1630279) (lf 13208364209916567371846) (lf 3375425))) (node (node (node (lf 1417361) (lf 3375485) (lf 1417361) (lf 1417361)) (lf 12684992677) (lf 14966972615) (lf 1958063)) (node (node (lf 7822122132367603810436) (lf 15301927012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614297257) (lf 136903762043093) (lf 141304224653533)) (node (node (lf 4093878299) (lf 117660227125306) (lf 4093878299) (lf 4093878299)) (lf 140200551866527) (lf 1144036915530088654) (lf 3227925)) (node (lf 30239321546787) (lf 14564253893) (lf 66527500754985) (lf 3244363))) (node (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 5839151123) (lf 17248936145)) (node (node (lf 118208171548823) (lf 12483436602) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559979) (lf 122610379350227) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (lf 175925887369248) (lf 15504023779) (lf 3277083)) (node (lf 1384489) (lf 1044953874766004360) (lf 136904835899561) (lf 3490135))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 155655) (lf 155655)) (lf 10920940888539839889416) (lf 13758980291) (lf 16712016041)) (node (node (lf 1695903) (lf 10200743941) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 14295916739) (lf 17248886993)) (node (node (lf 118209782210711) (lf 14630469649) (lf 118209782210711) (lf 118209782210711)) (lf 104466222637210) (lf 121510733373595) (lf 140754603065566)) (node (node (lf 2080595991) (lf 126458467762266) (lf 2080595991) (lf 2080595991)) (lf 6644342851) (lf 1859779) (lf 3309861))) (node (node (node (lf 303109) (lf 3539303) (lf 303109) (lf 303109)) (lf 8560118009301034123400) (lf 14832738507) (lf 68726792429613)) (node (node (lf 1812127763) (lf 15435874309) (lf 1812127763) (lf 1812127763)) (lf 12685090981) (lf 121510599237829) (lf 1851602)) (node (node (lf 7969714099905612644488) (lf 117657945423896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021037) (lf 1135028616763703452) (lf 3285391)) (node (lf 1318945) (lf 11953868503918561476612) (lf 1062977070778040516) (lf 3506487))) (node (node (node (lf 9739988966106397196292) (lf 3539315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315267629) (lf 7449731147) (lf 16980484269)) (node (node (lf 10182981046450943836164) (lf 12214255623) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1396149973036613654) (lf 119311441748167) (lf 8389615675)) (node (node (lf 102815008776339) (lf 139649252048936) (lf 102815008776339) (lf 102815008776339)) (lf 34638576148511) (lf 69825364451407) (lf 3260685)) (node (lf 1351717) (lf 14430036163) (lf 131407143526599) (lf 3547567))) (node (node (node (lf 1679517) (lf 3506557) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 1513254010252525584) (lf 17114718383)) (node (node (lf 47830836387863) (lf 16912449543) (lf 47830836387863) (lf 47830836387863)) (lf 136901614182553) (lf 16711885013) (lf 140754468831420)) (node (node (lf 10805813403) (lf 138550948364346) (lf 10805813403) (lf 10805813403)) (lf 1144019321196298398) (lf 23623090256) (lf 3227927)) (node (lf 56628003266595) (lf 14564253833) (lf 128108608659625) (lf 3260753)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (lf 92919941079177) (lf 14698537163) (lf 15906463915)) (node (node (lf 139273) (lf 12214255621) (lf 139273) (lf 139273)) (lf 3288719401) (lf 14430134419) (lf 1071986469257216176)) (node (node (lf 7896026205551489900678) (lf 15435874321) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1548349) (lf 999920078253801626) (lf 140203706269886)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 13624713411) (lf 59930162274341) (lf 3195179))) (node (node (node (lf 1351813) (lf 3342701) (lf 1351813) (lf 1351813)) (lf 1342097980676988962) (lf 15906513101) (lf 2072813)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 12617973924) (lf 990910679573217428) (lf 3080313)) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1135011022429847708) (lf 6376087639) (lf 3449251)) (node (lf 270365) (lf 117111747289283) (lf 1062977070777794724) (lf 3440955))) (node (node (node (lf 237585) (lf 3424633) (lf 237585) (lf 237585)) (lf 11879686315) (lf 14027448523) (lf 69826438291535)) (node (node (lf 10537312403) (lf 14227767303) (lf 10537312403) (lf 10537312403)) (lf 104465954168982) (lf 122609976533143) (lf 2072701)) (node (node (lf 837756402579759250) (lf 119858981978166) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216672815) (lf 122610245099727) (lf 3211535)) (node (lf 10773096719422698307588) (lf 15503909063) (lf 8781695141208057757862) (lf 3227973))) (node (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (lf 7449468971) (lf 1728595) (lf 17114718415)) (node (node (lf 84022336846697872777953286) (lf 10200743953) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638576115739) (lf 1117012018962530456) (lf 69827243663455)) (node (node (lf 10805813397) (lf 125358553464916) (lf 10805813397) (lf 10805813397)) (lf 4228358177) (lf 23622975520) (lf 3424537)) (node (lf 127005338443943) (lf 15638143173) (lf 16712016103) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 5436448843) (lf 15235375275)) (node (node (lf 1187977) (lf 14227767301) (lf 1187977) (lf 1187977)) (lf 11879702697) (lf 46734814781461) (lf 1007715)) (node (node (lf 10330320810210796666888) (lf 16912449553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860077) (lf 139103053766869) (lf 17249050873)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (lf 15235342531) (lf 13134568224772871192612) (lf 3178801))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (lf 102266259734699) (lf 8707854109071898132676) (lf 15906676941)) (node (node (lf 14161207443) (lf 139271) (lf 14161207443) (lf 14161207443)) (lf 103366442385556) (lf 1761367) (lf 136904835801273)) (node (node (lf 10404224882845128286226) (lf 102265856147496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341791) (lf 6376054863) (lf 3383707)) (node (lf 88521156264080) (lf 15369674949) (lf 61029808365639) (lf 3277117))) (node (node (node (lf 630829) (lf 3539321) (lf 630829) (lf 630829)) (lf 11879686309) (lf 13893198023) (lf 1958119)) (node (node (lf 117108525703317) (lf 14630469639) (lf 117108525703317) (lf 117108525703317)) (lf 12416639129) (lf 999917878962077846) (lf 1711436586065690684)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 105015911309471) (lf 140202699612319) (lf 3326223)) (node (lf 15369347237) (lf 127008023109831) (lf 1908841) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 3539327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 5704933395) (lf 16040960233)) (node (node (lf 100615582834835) (lf 12214255633) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124558541550600218) (lf 12765696389844703002650) (lf 1720444884832075870)) (node (node (lf 14832345237) (lf 139652204838996) (lf 14832345237) (lf 14832345237)) (lf 175926021685280) (lf 6778806307) (lf 3162395)) (node (lf 1035923583082487942) (lf 1044949476048404616) (lf 1908965) (lf 3408215)))) (node (node (node (node (lf 106662426886276) (lf 3359079) (lf 106662426886276) (lf 106662426886276)) (lf 101716705222793) (lf 7315529805) (lf 129757540335786)) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 1531270608053633044) (lf 811059)) (node (node (lf 1261025489527668744) (lf 92369177608216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11658900734477227884572) (lf 139103053717709) (lf 3195139)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (lf 46734412128323) (lf 125909316706469) (lf 3359031))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (lf 4094009387) (lf 6376005711) (lf 16980484325)) (node (node (lf 46730922074131) (lf 10200743943) (lf 46730922074131) (lf 46730922074131)) (lf 34638307581975) (lf 1540282755446358038) (lf 136904768684216)) (node (node (lf 120407194837147) (lf 125355600674856) (lf 120407194837147) (lf 120407194837147)) (lf 8523341879) (lf 8523603999) (lf 3326217)) (node (lf 2886000675) (lf 56630687883331) (lf 13208364209916567371814) (lf 3408193))) (node (node (node (lf 1679505) (lf 3391869) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 16040714439) (lf 17114718439)) (node (node (lf 1237015) (lf 15435874311) (lf 1237015) (lf 1237015)) (lf 136901614297241) (lf 119311441764505) (lf 141304224653501)) (node (node (lf 2214830101) (lf 119859250413626) (lf 2214830101) (lf 2214830101)) (lf 140200551833775) (lf 1004422578034032798) (lf 3277077)) (node (lf 56627600613411) (lf 15637995717) (lf 66527500738601) (lf 3260747))) (node (node (node (lf 1302663) (lf 1106053) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 6107586627) (lf 17248919785)) (node (node (lf 118209782161559) (lf 14227767313) (lf 118209782161559) (lf 118209782161559)) (lf 105016045559963) (lf 122610379350219) (lf 141304358887647)) (node (node (lf 2214846491) (lf 136353804124246) (lf 2214846491) (lf 2214846491)) (lf 1597507) (lf 1876195) (lf 3522845)) (node (lf 26940786663461) (lf 1663051) (lf 15638241449) (lf 3539287))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (lf 10920940892388331929608) (lf 14698520779) (lf 16040960203)) (node (node (lf 1695919) (lf 10201636888) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 14295916691) (lf 17248886961)) (node (node (lf 6715326495144419672198) (lf 14630920282) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855787295844155546) (lf 122610245001371) (lf 140754603065534)) (node (node (lf 4228112411) (lf 136354072559706) (lf 4228112411) (lf 4228112411)) (lf 5033746499) (lf 1876069) (lf 3424553))) (node (node (node (lf 565253) (lf 3178861) (lf 565253) (lf 565253)) (lf 8560118009301034107016) (lf 15906480331) (lf 1639370194458083372)) (node (node (lf 3422740499) (lf 15436128358) (lf 3422740499) (lf 3422740499)) (lf 12685090965) (lf 121510599237781) (lf 2039929)) (node (node (lf 7969822190145161576596) (lf 119856968712216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021021) (lf 1135028616763637916) (lf 3326211)) (node (lf 2214846489) (lf 11953940561512599404548) (lf 1062977070778040484) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094009381) (lf 6375989319) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 12214919222) (lf 86321931657363) (lf 86321931657363)) (lf 105015777091735) (lf 119311441748119) (lf 8523833435)) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705591) (lf 69825364451359) (lf 3293453)) (node (lf 55528088969251) (lf 15503777987) (lf 131407143297191) (lf 3391811))) (node (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 14027448525) (lf 17114718439)) (node (node (lf 47832447000599) (lf 16912539772) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424628641944) (lf 14564368537) (lf 140754468700348)) (node (node (lf 10537361557) (lf 139650460008506) (lf 10537361557) (lf 10537361557)) (lf 1144019321196232862) (lf 23623090208) (lf 3277079)) (node (lf 56628540137507) (lf 15637995657) (lf 16712016103) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (lf 128104447402149) (lf 14698504387) (lf 16040878283)) (node (node (lf 270353) (lf 12214902838) (lf 270353) (lf 270353)) (lf 3288703017) (lf 14698569923) (lf 1153052362329948336)) (node (node (lf 7896026205551422750854) (lf 15436226662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094124077) (lf 990912328639266970) (lf 141304359002361)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (lf 15235326147) (lf 13134568226422340206660) (lf 3244331))) (node (node (node (lf 1613957) (lf 3162479) (lf 1613957) (lf 1613957)) (lf 11745468587) (lf 14832738501) (lf 1941709)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 12617973908) (lf 972894631594852500) (lf 25233924200)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 6376087631) (lf 3482023)) (node (lf 270361) (lf 125907840311491) (lf 1892455) (lf 3522875))) (node (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (lf 11611234469) (lf 14027448519) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 14228185172) (lf 117108525670547) (lf 117108525670547)) (lf 101167352037526) (lf 999917878962176198) (lf 208915598884972)) (node (node (lf 981871590655615122) (lf 125356540198966) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216672799) (lf 140202699612375) (lf 3244303)) (node (lf 11611218085) (lf 118211393151171) (lf 1044962122311188646) (lf 3342661))) (node (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 4228243495) (lf 5839167571) (lf 17114718383)) (node (node (lf 84023517438318590189256710) (lf 10201735192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94902964506261946789871642) (lf 1794139) (lf 69827243663423)) (node (node (lf 12684894365) (lf 126458065109076) (lf 12684894365) (lf 12684894365)) (lf 4228259873) (lf 1859683) (lf 3473689)) (node (lf 127005875314855) (lf 15637979273) (lf 136904835915945) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 101716705222821) (lf 5167996997) (lf 130857723248842)) (node (node (lf 1319057) (lf 14228168788) (lf 1319057) (lf 1319057)) (lf 11879686313) (lf 186922681647172) (lf 1007699)) (node (node (lf 1261025489527685140) (lf 16912621692) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723570860061) (lf 121510733455517) (lf 141304291885304)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 14161633475) (lf 13134568226422339960868) (lf 3211569))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (lf 1417261) (lf 1695823) (lf 15906676909)) (node (node (lf 14161240211) (lf 1187847) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 47834326425623) (lf 140754200363224)) (node (node (lf 10404368998033204142098) (lf 116559507521576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341883) (lf 8523604055) (lf 3178761)) (node (lf 2617548835) (lf 125908377247941) (lf 61029808365607) (lf 3277119))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 14966972619) (lf 2089199)) (node (node (lf 14295441557) (lf 14630838362) (lf 14295441557) (lf 14295441557)) (lf 16711622839) (lf 999917328870719638) (lf 1711436586065690684)) (node (node (lf 2214830107) (lf 139650191573046) (lf 2214830107) (lf 2214830107)) (lf 140200551866551) (lf 140202699579599) (lf 3178773)) (node (lf 1026915284316102788) (lf 8486466157489704943750) (lf 66527500755045) (lf 3162443))) (node (node (node (lf 1302673) (lf 57349) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 6107619411) (lf 17248936169)) (node (node (lf 118207768879251) (lf 12215001142) (lf 118207768879251) (lf 118207768879251)) (lf 94905178115550791936065562) (lf 12765696389844702937114) (lf 1720444884832075838)) (node (node (lf 14832607389) (lf 119861129461846) (lf 14832607389) (lf 14832607389)) (lf 1441185969645944864) (lf 6913024067) (lf 3195163)) (node (lf 8486322024707362447494) (lf 1044953874094915720) (lf 15638241449) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 7315497029) (lf 130857051963562)) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 186922681532436) (lf 679987)) (node (node (lf 119307280507017) (lf 100065759117336) (lf 119307280507017) (lf 119307280507017)) (lf 12685107373) (lf 139103053717661) (lf 3219847)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 55530505150531) (lf 130307766132933) (lf 3408183))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 7449747535) (lf 15906676941)) (node (node (lf 46731190509587) (lf 10201653272) (lf 46731190509587) (lf 46731190509587)) (lf 1396149973036711974) (lf 1540278906820018198) (lf 1153058409375531192)) (node (node (lf 102814874558611) (lf 126455112319016) (lf 102814874558611) (lf 102814874558611)) (lf 8523341871) (lf 52232909938767) (lf 3178765)) (node (lf 3422871587) (lf 56630687948871) (lf 13208337187768711561254) (lf 3440961))) (node (node (node (lf 1286277) (lf 3416479) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 16040845519) (lf 16040911055)) (node (node (lf 30238247673875) (lf 15436144742) (lf 30238247673875) (lf 30238247673875)) (lf 12416524441) (lf 16711885015) (lf 141304224522429)) (node (node (lf 4093911069) (lf 125356808634426) (lf 4093911069) (lf 4093911069)) (lf 140200551833759) (lf 1144036915530088606) (lf 3326229)) (node (lf 56628003282983) (lf 14564335815) (lf 15638257893) (lf 3342667))) (node (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 6107586579) (lf 15906709713)) (node (node (lf 100615985488019) (lf 14228267092) (lf 100615985488019) (lf 100615985488019)) (lf 103916399583387) (lf 122610379350171) (lf 141304358887615)) (node (node (lf 2214846487) (lf 138552827412566) (lf 2214846487) (lf 2214846487)) (lf 4765294659) (lf 15369789635) (lf 3359011)) (node (lf 26940786663433) (lf 1486230763086635074) (lf 2040041) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc63f480e70e6a1fcc25e4b6f8136026432b8b6d8c5a1a3a5b5c46f092d2da632585ba96cf026404a82db16512d9617086b896c711bc24c4b61946616424d5c6a113561aba5afc7110dc92d7619b8b5b835e0dd25acc7110dc51f0e1ba87338e661f0a5abc5370de926b64d6881696ab0b5c1564b538bae1aa25a8c099012a07bc10f4b4f81ce2d3619882c096970e6c2584b4983c216fa5a3c47308ea27225a2c5e70e2a1ae25a1c79d10d61da25a0c32f05a11c7642c871c967f06bc1bd4b3d835a1d063a0807496770eec25f4b3985c2089a59bc8b710fe022c06f80e313691e4604d80990e221e4259ac73f00ad26be2a789028e3726bc42647198e361c6253cc48914f12cce03a86510ea6201c41b474d81fa1d323ebc8570fad2cc61c6842307712cbe241850a965b1b9c372851f137d2cae2b8865513292ca60f78224961f0f545874b2787a617242e7866103e52c9621783b8964715ec2d44b2189a20f7c26b49d38a36274a58fc3cb0b91298e26e8a62963b19542e44b1b8bd2172a58cc6c70df12c5e3638aea962b1fac395880b0acd2c4e4378b1195321aa2587c65f0b912c3631085a4961714b42b34b098776174a583c5cb0662076415f4b05868e2af2581c26b06f12b563568ad510952c06522884a8fdf1fbc57fc6ab0e62214a57ec56f03b2172a57dc2e30d752be617186b895ef1b3c57aca3d10b52bce27186bc95e30c345124aef8cae2812576c53715d70cf437c4ae9943e12ea573c84f0fed279e4f384ba95cb21ac3f94ae385c62b8627586bc95bf229451788a08f6f1d4441a87b69547074c2fb85a6951318b43714a8589061a923c4c57d0d491dc60e985f70afa1dbe31585a68ed710f45514755804e008c24f472d89b2134208ec11d1152008c01086ad10a61cc43b88ad28e5301d43948754823b03743b580e70e5a223408e8a7f15121c54456472f865e2af2396c0dd0ed6039c446872d023b06bc0118021023a1dbc397878915092b7623b852d09e91cb644681af0042008c08e876d0e5a1efc3b4873510d229fc1978375157a22c43878357115a0c4c4484adb82961442548c69f09351dae44c80dd004e008c01081af023a1dac3b6872b0e5a1fac4068adb141a2a4256dc52b0acd2b661dd84d695af0b5c35e4ad58e561fac24f4ad3835e0472568c3230dd12b3e0a5830a959b18fc034478b8e661e2a565c62b0d192b2632686f48f0f213c3c34a2f804e00945174ac7876a1692562c5710b752b0e2b885be958307bc2e54a85942e0b5c0ec8a850d712afe1ab8304957b14dc37c4abb8aae19c43824ab9879a172255bc1ef14912ad651e880895670a0c0444ab18e5a20324edc9db10d12abe2988566955b179c35b4aab877616ea554c2d70d752a9e3b8873110a61ab2552c53b0ad62a8e21f86f4950b009401085d50c0a2a1240ac85f10292a864298a9f90221dc254ec5ff0d6d2a6e3ce886b0f752a66396884c8eeb215c3ba4a978c0a290a54ac1a106d12a4e37c844b0ded2a4624f88948eef21643bb4a8f8a6e2a363568a3f0df12a2e25d84490de92a2636286c111220d5c4584a8786460c12542c20511112a06013802315012a0e3368704950311bc24d4a7f85ae0b3253ec3130da529ee397878894f3153453bc40d0a2129d6324806894e719743834a7187a6135a537c6af14db1b4c535c84b14d3217c42e4a6789b61aea50dc0270046286a532c52b0df1298e24084d294c3137c35b4a5f8a621be252ec52b09a1296e3ce8a598e6a295e42486ac94ab195c3824a53881e1442528c7eb149f1cac526c84b0d59292e51f86ac94930b4c1674a478e621fba522c85f0fd5290e17086bc948310cc2934a3f909228f64358868946f15c451b4a3b8b7628e65098848946f009c0128a358b2628ce4fe86ae9463153c26b47258e4a04da517c5710b2528b632a85ca8f531cd43d44a2b8e6a21243574a29879a2862513c3b507f5289631986e49447139435b4a21877e12ec22585ba943f1fdc427886e943b1d3c3e9c8470fa514fe23b853f077e12ea50dc4710935286624084d909a51e4632e86908e4b1dec39287910459285e16b82ce942b0f342f684df0b9e1a8c2694a1390d62072508c42f00d1283e2b88590940710945014a0d8902136c2684a0b8b52169c218864100d1281e22e8a069413195430f4a07850e0222502c7130e09280e21386e29403198c4ffc7110e0927f640a885f109527ee07580e9136927e641d882293ef02ec24c49f586b6156438649f3890e1a924f8c3050342142a4f7c14b0a152066397881893db039c16049eb83c20afa4f4c4bd0932279e4ed87f293cb10cc30b49e38c221a924f0c60b0d49277e2c086a493bb195c38349db8e6a1fa24ecc73513af1fcc25d49d58922123c00e49d38a3201a24e8c327137d273e30c861f04be109c034474d89c2134a3a0c74d0e3f015c38f87408e331c6400849cd8b0a103c30e49cb8b0a00724e4c01100ae1c6442b873e938f0afc4e2c849138721ac3ce49c18e96215c3f049bf8c7618e403449bd881a154c28449bb868e1bda4dcc3cd099d26de2048398936b079c0f489b3802201d438e88590e9926c63a68074935f1b3c4d6c72d10c126ae41e886b109126a61c7838d0c2d269e1dd85be934b035c25749a383a616a24d0c02b015e059c0a6807700d1) (ReplayFast.packedGroup 6 0xbb45e44a27813602545134ba5974a16f261ec57d0c6630f44878c3f1883178c2d24c3f80ba01641da8522987b016402e85230b5e129404d8095076a0fcc61e83930d4930f645d807b07ae30ee24086a4958f17d45634c398c7a026c04c87150be61a4a61bc481099d30d61cd849698670cdc37b4c318fde125a58ac0e716e60cf458a82c0985f0c8c5124c2d858227ec15f474f8e9e01d251dca3b0d5130ae3338704894b241c02c805d0a46139c2524b6d8c962db2252c4a509ca244a5e5c6551795308e31e8b5e9723026c04c85d51721129647784a509b2240c23b852d1846213c6124c29835e15b2613c71114a930964068b889847026c04a87f7109a12ec1dd8b8507e9307e55a8566983b28ac3ce4ab1835e2ac42b349b994b60b02407c56d0e6b2044407450380ba016428185268e5712044dc450380ba016429484830d4a140c1ab88f70dfe0cbc4f08a0512261ab402c805d0a52212c395885d10921cd43ce8483122e278445d88831396052c288861506120c3436980d10d32307c05c4503983a27843868303060a140c5ba89e28a07140c0a58c1b98361a92610ca6b0db1307e06e82c0983b1b7c4f0805d00b214a429384830e1a1a9460d814b0a22184c1854c1b9176220c4e54c198cae1c32600c097012a13941718c00982f0c341824c158afa304623686a497fb1a542df4bf18bf21ada5ebc57d150927a63618b9493c32ff448b8bf117ae240c4f4852b00f601dc45d888313c21c04389855d1226120c27f8b9911de1ab4424884b0e6a1cac3f9885d01ae29f447d83050d4a0c343698697139612f406e80b894fb1b1453e4c03813602646014c0b86ae1c1a4f0c9e917e22ff448b809b0132304448986570d221a3c5c2862110961cac42e8c0b0d9e0c3418986c311f6241c24184ff13c20c22608c6571821304e57288089823026c04c85ff0d21303e34c82be981b180c4794c0b8136026460486d8949f293c42e4c098c42195c3474c078e5621743674c058bd217d448785711215300e32b869097fb2f5c4f4807b00ee14542ae4bf197ae01ec03b856297c31b0404d809917f92d262b88b4897af2fc45eb8be10a5601ec03b856109fe245c47b891b0d8201e403b836915d621a439a885b0da60c341898bc89803035c0964beb97d61a925fdcaf50da52fc65fd8bf117ff1ab44894bfd8d261a44310864b0d9e2bd437a4bfb97ae2f8448b8bf112361b04295809b01322fe6424884b0e6a1cac434885d0dea1b3c325862117ef1c5c3474b81813602545c04bf58e361aaa5f9cb130de92fc64f484db17df0b5c5f6c5ff0d792fae08189ca97d3159c5f3c6d317cb29a44054be3812e025407e82dd02552f864f4807b00ee14542b04bdf973223ba5eec0d702492da61dd8b6897b703441594bd985ce0ac25ebc05900ba153c2938bd38e222dba5e8c36d0acd2f3e06b82e693d3017402c89e9179e153c2914bcf96fe27a447f852b00ba016448d8523091213f427f8bd10132026c316868f0c962f3c5e9873510d21bec197833711f62f56352861106152f4e2ea88490d5217fc4894afb89c62bea5e8cbcf0baa18b403c88bb00b6220c36f86770e2a186c30b891313961aa45cc82351092212c47783050e6a1cac07b832f10d21fac05c86f901761a5c24c4bcf8c5a026c04c8bcd0c961a4c36f87151226292c37a86fb0d920cbc5e44bcd8136026434886db0d192f2e04d80990e2a179c3484bc9860a23ea5e3c5850d492f162c0890e978718842c74a1d943a01d2558cab10d512f0604d8095177f0f342f684df07f12ef626f86bc97772e244774bb983c216f25dbc86f0f43213c3d04bb590de2ece4278820976321cc5238496975f026c04c862d0d252eb6528849897571b1c3ff883d10d213c435086f507fa15bc32586169753160430b4ba78e6a21a45754ba381fa04aa5bfc05d00b214a24ecc3bb13b12c563fd88110f4927a65bf807700f6157427f89e90a562c525cfc7f510be20fa58ac6a5173e244c4ef88ff120611bc03d88bb174615fc1eb8b14974b07844794b158136025427585f911de0fd40d7839b162a125a5d1c5ff17452de61868b789747026c04a8ba1072a0e3c1fa4ba18136025403d88bb00ba220c1eb83b907e92e7e47f89030d5a11bc45d88831092212c39a872b0fe61fac25e8b6301ba02ec05c89ca973b22ec441858300392e6e2bd86a497231a44349865d0c7a243c5bdc5d7121527a647f89031722244c4f4852b012e02545cc88ef024a02ec5bd4b99835e1ab45cbc56715632ac44264b9180f601dc02e80591722158c387852897232e4435d4b95861a1b4a4f3c9e716c52e4e1dd83f2972323fc481846f0a5601ec03b805d00b2158c294870f15520b8c47b88ef171f039c0d784bd171b1fcc39a88090acd2e2e4058b89835e159a4f4c8ff0a5601ec03b805d00b2158c2948b8912261c3c4f44b89920603745c3c46f170712f452cca590fe527a604b809500ee22ec4f48b8312262aa408682e302592e0e06e890308de026c04a84bd0fe61cd43f48849092e0e6c5c14b858baa1aba5c1c6af170317541fd49e981ba240c05d846f13d12dfe02e805909f6148a5becae510911cc63fd80e706620a6c39887a505812dee5288b6296f302ec1574b7785ae23da5bac07700b202dc0a74b7381ce12f257fcaff0ff5)) (q (ReplayFast.packedGroup 6 0xd7c2ac870895ff238c04449d7833a135a3a5c8570e95272e2728986909b1a845cf84ba8fe700ac01784b08e7f1fcc487873f12361fac48b8b751226278432e8c488fe7243c39f891b0fd6242c5ba891313c2026c04c807900ee17542ee88f30cba1a4438685810b9607bc4e5473f8fd6245c3608b751226242c252808b10fe14dc3f986a91096213442f884f10ba203443786d30d9e15942b38b57157a057c12586230ed609cc02b86510e7e20be42b882e8fe7245c37585d50e2e2f823f5c90b13ae243c3f585d518951fae5ba891305da243c252851511fe11bc25a809b012a30c43f5839b09da17a41fd47eb921e1294176851511fe11bc5ba89130d5230c4425884d10920e8442f884f10d61fac40687f30932303429b8aff1235303608888b710fe12ec25e85650ace027c21d815d078630343e84aff85da27842c086670e0a1b6c30b85010d49275e25282ed0a2a23fc23784b516ea244c48589e1116e022c43f85d70ae2275c276811115fe2d4c618884b10a221241d0885f107621ac3f588230fe612642dd8a210b7e12fc25d827113f6027c29c8c1b80ea03b43a888350ecd2bfe5ba89131216175c57f84a505da14545ba84b513c2244c4eb84ed1216175c47f846f16a630c442583a310be1fac24c8c1b188f2f4c48d4c1b9226242c5a9884d109e20341df81110a6e12f42b28567013e06b4045887f08ca1f8c606c8590eb2030a4ebc90b11fe275c48d85710bae16bc23784b5116e026c04a808b00ee016445d887f00f62d4c618885110920e6c1d0883b10d62dec41187f307e628842df84bf07ae076406e89fb0036123c1c888f70a220534603c35705a1275e2eb846f0a6e2d4c6188849073621ac5bd89d6980b037409188ee975f1c3c3824b7596ea2dfe38a85ff175d2dd65bf84e516e92f3638986b696eb12945ba8b7f096a2f262ff8a2a96af1b045ab4b938d821b3a5bdc09b012a2e4a5bac2ed13be275644188bb13a92b2e2c082ed00b20174542852893c7026c04c86551595205e2728bc88fdb213c3f647f78d82301a2e1c84f102d129648184a51226137c2e1476d909e1db22e1c4a51226170c38a84a5153a244a2e1c5c3094a244c481805900ba136c29445c385da2dfc252891313c2240c24484d10b8601e403b88bb180223bc08380b30fee246c35285110c1e1c3438289cb8a060d823fbc48909a202cc47b89cb065e0d1c3fb88fa9397122426880b301ba245c47b86eb00f201dc1b481af0fee23ec189829b06ea2a6c16047f786161a943d3c6150a211e7634f84988b87240c252891313c2016402e8529141a040c17687a71205129648184a50b851cae26c872a8b87311c2e1879c8f4f122460d479d988e246c48b86c105da122404d80990d5a212c426885f109e217443786cf0da61884186868f0c961bdc1978a7d11f6278c18146bb82be159a2e1c6a70e2d129648184a5188e246c17688f7091227842e184d701ba1fdc03c8077110622ec3d386df06d21ab4424886b0f3a0b0414d86a511f6272c07b86ba8f4f246c5d78b6d0baa1aa44268849109e21ac437879d16e917163e287a68b870bb462384890b86243c1dd82ed0a2a23fc48d85c50c9618b45bd833d0d5a212c428884d10be20ec42787eb104621bc37b86950d2e16ec24b85d70736242c2be85a496f7243c1dd85d50d52214441d8823180a16ea2e2cbcd0baa1aa4428883b1046175448783bb0d4a15bc2df81e11819170e17684890b85129617689030912278425284d709a22dec2e1c6a50b8617145e64b7b921e0eec17684890d5a0f8c4288bcd10761a9432588230ade15f45bd85ba989719545e644a592060bb424484a4988f2f4c32b89e1122e016402e8529188e3126354884b10be21743828ba594fa2e92623c5d5188e243c32e85811571311e2eb890b09b22eaa61ec6150611309630a830a97d70cf448d4bdd89121a925ddc48913bd2e9628188fa96eb0b0434c86f68fef0cf447b46bb80ee22ec08380b30609129644188bb17d50bb602c805d0a4612944f082ed0d761cac48146bb8d76244c48384a5012e025423b852d0fee1754354884d1092213c4358c250fe623bc25e80dd17b928ee3888c2a90d31b1c5f947f7988e241c296847705da129404d8095179a1e44325891b0d8e1bd4437884f0fee12ec1dd83f885db1294176886914551fe625d85bb13f21fe2515c09b012a22ec03d83f907f60ea41eb4869988e0bb45e6864b0d76244c4878c3d121615c42eb84a513c2120426783bb14752076515881c85db243c1768868947f28fc37a42ed8d76244c61e890b0bae311c252890713c21b7c36d8711123614c45ba890305da2e125bac9070d8e2dd45b7cb130df121a635d8913121e30f448585d7188e241c4348b6f123521a6363853116da2fca35dc9e118921aec52a891a8d77311c48385310d8e312461e890b094a2db4556890f0ae21bd44378869109e21ac4108809175e2e9447b8bbb0d752e962ea860117492eee16e8bba96db026c04c8b6c98931c54623c05900ba149a622c09b0132188432a868c987b016402e8c3d0a4d310e427884d0d5930fe53e8b1110c12f262fc8a269757175451342ed8a8211dc425884d1092217c427886b100221bc1764b75865e01dc02c833711f60c140a78b7501661342176c6c7175613d437c812f065e) (q (ReplayFast.packedGroup 6 0x344e1a382c09a230d2c1a487409a1f179c35c413382662722686c75b0e85342e19889569a13024c047856a8fbb1dec3ee83fe9a0f25e42968982920f241c00c8017100d34163a88a569a070e9c00887ce9a031ab44c34cff8d921b2c4c54cfd8eca1d3a67dccbf0ff621b267cc3a3092d33de296895a99eb25ac296896899e711dc25e4cf1909228f46624cef8d921b1c4ae4ced8d923302674cce919d714c429b897699d32604296898a99cf0a6c15f4ce5845e186a671c5570ab20062670c33119bf0c4c1b94cdd87d20fb43464cdb81ce130266cc9930bba251266bc64100d20edc2d54cd59946185a669c08708ae187c43c823499a317a42e44ccf8bba2ac2666c45b08ae0e62665c041007a134a664c19f0219331e22d83d699833304662c3370df1330e0cd814c99832bac4a34cbf868e1be25a4c993128a26645a48956997b020c2b1455f805a00ac158455b8abe02142ad4cbb810201f42b14cb98cee19f430b4bc78d8a1b044b34b27890a2f1a51bc19f021123ae2c185c891cf238c29384aa91c712bc0ba84aa91bf01ec03b855c9197278428988ca91b71b0c362895c91af093430c48d380ca0532467c041007e174a25bc57103c21fec2df84b70585232e27e851710f201a2463c0d111870ac415788bf84b6075a45dc4e5117317b435e48af881e0e6244fc4e510fb17e435e48798c2e094c30f486b85360cc40f082bf15360dca42fc1cb141d21662c18b2690af175c51b401d91360072427c897109d211e4478846908b22bc42248439156210a420c8b3108120fe443883e907b229c41e4835914620d2414c88b105120464498810900f227c403408991060222402c883100920064408800807700a401d403190f600c23dcc01f0f71012e014804a808b02340224047811a011a022c0330089011e0198046811321f404440198032022200bc01701110076469801c909f233c00e4847918e0072422c8e70039210e471801c908323ac00e483f917e007241ec8df003920d646d801c9053230c00e481191960072403c8d70039201645d801c900322e400e407f80fe007203ec07d00390106020801c807f00fc00e403b80760072018c03100391ee643c801c8103020400e403d807a007202bc7b900ad00463dc80108e7b1ee439e475f8f721d7a03ac80700e91d1641a87448e4f20d43934723906a1c8a3f2c8350fc91f7641a87dc8e43211c3904783908e1e0a3b2c8470ec91d6e423875a8e77211c39d47ff90b220a23ecc8590fb11e3642c878c8eb321643ac476190ae1d823a9c84f0ea51fee42f883e8713217c1c447c990be20023d5c85f0f551d464358750838721ac0e147c590d61ffa0b1c7c502c51ebe3e287ae8ee71f143b9474990221d223e3c81110091dfe40887fa8d432114350477d90861a823a9c8410d411d4641e86a087131f1c1c447498f920e220e1c77f0385058e3be816280eb1d4c03a47458ea201d202bc74900ad1d0e3a180568e4f1d1402b40118e4e0042391c72300211c863908010964f006459349fb806a27ea4dac037136928e62b88a38979313945e44b058d922c1235fc2e50d7d2e463888b9081df00d40774a098b022822148c0910521031601180c493771b244dd41cd804a0732078c03501e103b601a80ec878300e41e043c380720f0a1d3c027074d0e9601383a4808b0084022446581261192023c021008d030e01180c2996f1b0437b4be38bf22ef25b3c4e317c5278e2ef89e2967717bc5b34b25805e2c921ebc04107ad036e01580da8533026414c41b3812e06ca025c03b009506d604b81b4940f01045034107807a041a084c03d0211043601e810c821700f408541f7807e07da0f9c03f03e5043e01e810e8363025c0d841f9807e07e20fac03f03e90ee601783b883af00b40eb4b31805e2cc22e8c2c50582076434f8b3b0ba132d62068508996716042e94cb1881a1182657c489099d217642e86ac995b01240964cab94962d5a654c3b30b59217642e884a994f066c1824ca588ee25a2651c62f0c6201a2650c9bf0dc9327e11883028e971d2c03a4c9d88c615aa64dc1a50ad932661398271057d325e1a78c958a7a1be23a3c057100e1d1a649c4770975324634d858e991f1b043684c8d8ae225b23dbc7b700e91c7638e801098cb31942b54c8b84660a223e6c8470f9932261198302990f1a7c5b94c858fc61f2e42c87ca8d7f181427586be990701240914c818776172263fc6c30d9d31f6073892290bb217c42e86d098f7093c1814c798cce1c3263bc1e70af216f263ac60509be1afa4e0c465138201d2434c53110d131ce1d585a498e3153c3864c6f8776118c1f94c6d8c0a2ef2635c6050d7931a6205839898cf11dc4b54c6588c60fe2566c3b30b49273e185830302d2273a320c6411599318e0f782ca9043213c41085bc98c30a6c1a382f298bf120c28a86e7165e142412f8169140601a21b2c3cb0b9d0d8e1b2808306c5303e430880d0d761b4a41dc54b0df1208e4108823109e20ec43787a3181e1bda62ec51f0a3a01a262dc531173131660d083669473175c3558a390b7d315e15882ad02e6036a62ac62d16bd314e14d8c5186620afa627c60116c920fe41f86a0989b1c4c54e4ab3807e2aca625c66506b21c1a624c02b005e12ba54ec4df153930362f985ac97c3120426d84ac973f) (ReplayFast.packedGroup 6 0xb4158833d11660cbc430886515321cd435688ab05c620fc0d785671d4714ac38987089d430c3400a80130da61b643618621100e195c38685550aa6022474a82330a0e186a729c02b002a004c0168e530f4217143df88550d5a3a8a729c01500263a843df8a991ca6223c15f81d9058203740158015002600b415882e105c620a441f81e101ce229c50a801c9d4f1b0c3694ea58e2a2ab2751c8ab05620acc171830d16b620fa686c3a31a1a030a750c88f058203740158029002a004c01682b3061a0dd40d281251cb53a7e23884989d3b16042e6424184820dca6c6c4dd1b193a6e2f585ca9d33111c2dd4e97850e0da274ac23306b20c2a100c28b03b200a401685d5040208844454e9387421c82748c23306153a3e24084d918913a362968b72869f0d3c160818d0df13a2e31186ce9d13028409a40e3869e038c1604e878d5a2df425f4e858c5600bc01685f70b593a0e017802b0a2a3a0624184b09cff14c436386f91cfb13d4197812f06091ed639387b49cf71e943bf8b728fe7224c1a3829b0a6e1fca73ccb95060935ee29c8d7a9cef03ac25e4e75972a0aca739c751109139c6186885c9cdf14ac386434b8d920d2c64a4e6d86f2057c1b94e6b88362daa734ce6706ea05745b14e6782c22d8a732c1a90acd398e18986d09cc30e8424b4e5f869a326437b4e5d8466186272dc1af107d396619e82be98671b246194e5794d21b3c72aca450ff6162424b4e538d5a210a728c1a103360c1a727c62b0b5539361ba8c430f7d392e33286630111392669887818f020732723c5730aea1c625fec1e117f939162e48e438b9e19ac0f94e418a822c5a0c8c2e3110d04b60968129032206c271fc62d0c2d38f61978a729c7713946244e399ae6219271bc5bf01ca348271ac3a307422722719c75110b538c60d28566910719bc38347f39106005400980e705821e943bf8b731a7211dc42787f3100d38be26f801c99db14dc6764e2d8c4a0c6436c4e2b81ae0aba714c30d0565389e2ff83fa9c4b0e4c22783d69c470ef41df89b286570ca4195806894231b94371832906562842710c5c50d41387e1c583d69c3b14d466d4e1b82d60c2270cc30504a20c2a70bc1d30b4d385618d81ab06f5384e1608e0706761d2a708c35706052c762c08b1c9c1f0b5c1654e0d832e041a705c4471c13063c4d84e07858209bc1614e058bba1aaa701c019007915162a28ac89c03176c3554dff873612aa6fec54112f137ee23884f49bf32b9c25f4dbf8e8e36fa6fbc85b0f8a13c23d7c7af10cd291e523877c9beb03bc1604a758c8e29d26f9c039006a12fa6f8c737008937be02b87e69bdb0cdc3648d950df137ae2dd869b097534de69b89b09bd30c5c369411395ce1fb469c811316c5379e1cd8b6a8ca320e43284de5835e0de26f1c1e119cd37862bc81dd0b79377e2988cf09bbb1c7c0d4828d1361376e3998b3e9bb311c424b4dd7890213642554dd5813e03ba6e9c4dd0959374613482069b9f13642564dcd89d621f26e5c4230a1d3726534879e9b8f12042418ce89b8b219c6e1c7331b25370623c84ba9b7f20ac3134dbd8c46189438f4dbb81ba34e26dcc46f097536de27588b89b6b1f144044da99b5214226d9c3b50bea36c631585a49b5f12443524dad826213d2584c1d9161136ae0cd80b89b53066c2874da787fa185a4e2c5db03c21aac4e28ce69b4b1cac4c24da38c661ba2662c6c9198908fe18a86d1047e0bc26d0ca7d10ce1ccc6ce4d9f8c4a217a689c29b1a25367619b8d929b37033c0bc4d9985e20bd415181369b2f176c0f089c7938e1aaa6cacd8f10d9364e1898b5a9b231ab44258d8f94d229f26c6c481095d362e0b8812c916b0ffc3ef8057116a00426c4c4150ac9361e0c280a5026d36161da84ae9b0715c42ec85929b031ab4470423b837208ec11640a9898212ec05480ec823b027c23d84bc8043008c010811d023135fe1da84aa9afb11ec05284bc9af706042b34a8b8a922a2a6bcc44909752ba62a48ae9159134f629d8d3c9aef0e8c3a04d7590e635ce0d787350acd35c637386e50c92274a6b7c74b1362357c5d6849707460e8459a80bf0e3935b62f48ab89ad7357c6184d698396359e3a589b11ace357c5d64d67818202f459a839d0e3935961e684d69ac715d42b9871c9ac314dc69c4d578afa355a6afc47308ea1c726aec4df09a1356e3a5874f0e420e7459a4a5d8f3e21b416086f901ba29726acc0450409355e31985a697e313ac5f84d5588de26026a9c0fd1aa313841e684d29a9f08a430c4d4d84d609c41014d4b870a1fea6a4c30d025e0bca6a3c74b166a0e8c24f439d88e60e7424b4cfd8582326467e80ee9a8b17d43454d438912350607e8d3f89c2134269ec76b0ac92d9e47b88ef16ce240a69dc5810c3134e623784bc9a6f06a41ba491d81ce247269ac46f0ea5317e0d685669407006400b803e8fe7145437386e304be120c3f98c5f1a6a05cc0348a030a1e02bc6614d3589061454699c4e5095929862fc8a609a6311cc23a87189a5f14ac06e8a0c9a5b11fc390482d8c52015c4164d2b921a23743a04d29835e046a693c48109ba349607e84d09a4711f43fd4d2183be07744d94cf199e21aaa68fc0fd059927664ec86ac9a3b1cd42b249d993b2212268dc1770a4534665ad8d178e6621d268ac75b0ef1)))) (q (q (ReplayFast.packedGroup 6 0x58c0c882671146005400988290bb215c42d7855f110221ec00f8089010e07d416880dd01fa20fc0d782d71d56210c4228b530d822144424885310aa27e451e8a9f0e6616f42dd8cb70dea046c0ef8e0b03fe1c6c70a8dbc811316bc2e880611166058c02f819104ce228c00a8013105217642b8855f110221ec00f808904c606ac41f81af05ae3aac421884516a61b04428884910a621544fc8a3d153e1ccc2de85bb196e1bd40ec8e0b05a21c6c06e86250c46046c38f81ff1c2906ae6a1819082c7064413388a3002a004c2af889305ae0b54421883f16a62154399816300c222ca0b1ce5316b9018672980150026157c0c8805f05ae210c16a883f04ce228c5a988550e6616bc2a781af06ea0cbc2e88e4b0e19017e7298015002620a44038ec91126377c13388a30abe064416b82d500be210c41f824516a6376c42a405f802a004c41488071d92058c13388a30bb2157c0c882d705aa210c41f8b5310aa1ccc02f889708e230c202fc89300c2017c017802b005a06aa0b1c8930d96099c45185710abe064400a801305ae058c42182a116a6212c3fd84711d1d058e449819104ce228c2b8855f00c2017c017802b002a004c01682d705aa210c41f8b53109221543998163109e06ae24084b105660cb436f8b99035e2d742958375035622ca6efc267114617642b8855f0322005400982d710862d4c4258815141e217c2c781c71ca63b346ef88b29d9b099c45180150026157c0c882d710862d4c42a873310920b5441f86cb0ae200bc015802d10ba21141598163109e120425886df173206bc295837503570cbc38441638d96099c451888110f6007c23883a307421d4415187210e8604c40d580c102c5377e13388a30bb20054009855f03220b5c42186cb1bbd3b260098015100e0644764832f06ae3af445984371d993b3e4248a3d14bd3b36363855f04ce228c0c8888110f6005400f801305ae3aac421884516a6212c4248a69147a1be437b85470c9e1d2c38d86250c462cd4765c31b0da51c6e13388a30e362d4a764c01300be16bc2e8814f00260054403855f04ce228c0c882d71d56210c4228b530d86212c763ca691cf117460c88083020a1742762c5470df13b0e08282d09d1f3a3c42745498a922b2275dc4771d753b06231828b0d193afe23183f49d7b06441aa835301113aee2a084bc9d731a5c6184eb786821d0275ac6c70a821be2759c7110e113ac623b8eaf8a5a12f2756c46f097d29b653686ac9d47142422f86169d0b19b42a9870c9cb706040c186f89a33199c2e94bd98592135a591c70d0cee1c223f8c7330fe1223e14181f491170644015802d05ae0ac23f9ca690f791ad6186832f16b517460fa82d084cf15f468c420184de099c1b941918322228c1008e851115080600a8013040220f4015802d05660c3444781e10d6908060c888a3005e00b42ef8b228323005400985d110861fcc4478029005a1ab4424885513861ccc729837306ea0a2c0c8889b0402180c756822703b20b7c75142018fe6005400985d110861ab442a87331ca60dd40c8889b06e6080412288530e6a220443d801f10520a340d681a917b21d3c3a18535083a15925ecc01500261744421888f0d5a212c522884913862b943f988550e66394c1ba820106e609147578191113620a41468bd9112e06b472d846f0bba214453d887b003e1cec3ad80450186126c2c683a1040a076c3904e5b88de1fcc447888110f6007c07381a716e60b1425f844703b6356a0c8c191002a004c2708e5a9d5f1fcc44780150026064414f82c101be03a444384e100393a8614f84750ff5080600a80130fe6223c2e8884303221ab442a87331ca60dcc145884b102a3a840ec82011d5a20a40fe81e10b22229c34a856f0bd2195442e85cd108a0f7c316868c97b317440c8802b005a139c5ec4ead805200b430182209d43223c00a80130ba2210c356884913861fcc15f8ce70d32204442e8ea08d6b223c00a80130ba2210c35688491386212c53487f3057e339c34c86b49d433aac4224e53805600b47144e4f835e2e64717c56d087a119268cc02f005a393a3f9c013002a223c1988811067a22cc75585d110862114356884b14d20cbc015802d1d420aca2e8c015002600ac01682b105c620fc0c886b30566223c2e888b31a3221141918e530fe6226a68cc0150026064471785370d82223c19e8015002600ac01682b105c620fc159830d1a322baa455c0e71a7117460c8802b005a0ac435985d1065e27722e8c0150026064471780150026174441e888f005600b415882e110520784171883f01ce0b143d08eac8d6b204475588aa8ba3223c0c8802b005a0ac435a865d1ca6226c00a801305c620fc07386b31c7a1744756c7bf056639d61868b5a8ba31e8457385d09ca7137c0c848ab8da621120c8c013002a223c729829b10223aac4228699005600b473a88b3067a0ac4159830d0da621844338a990e661ab41ba88ab035e064273ac013002a223c729829b10223aac73a88449d5700ac0168ea986460aca751c83f01ce0b1273ac013002a00ac0168e7510c221944338a990e6a1ccc35688ab05620acc171830d107e06bc1ba8567065e3a8a73ace530d3200ac0168e749ca7223c0158015002600b4729832f06620cf440888b305660c8c4228ea1002600544478e530056) (ReplayFast.packedGroup 6 0x3840dd8e22986b23fc23784bb186a2dea76fc4ad1dbb121c24288049af714dc36088b7011621fc5a9884b1092214c54c8a69147a1cd46078b9316ae152455e86250c46193c6bd87409db7035c2564ed987f2387c1fd4ed78c020b6c35c4ed586460c0a6acc84913861a6416180e901ce0afc0c5869510a227e453d85bd1932388c3a581c70e6e3562769c2cf111e0b32768c01b01b53af615882ad02e63af2766c2ad1d930c7c19080689d7b097c0344e378e5220e26f5c5370dea12ec22483c28bdf17bc521447b94262b946f584bb0982193434d847908f638da6f5ca1315ca37aa75cc2e105c6012a755c491091e211a696c43302ee01a223ec47d1a59358e3e486c709e237ec37c8445030e02840ac82730e8a1d3c4d8877b0e42358c09a82a10ff53a3e36385310d52212c424885310d230c43e48a3d0e6a0e8c6fd86f91a7a15940c3827313813a0e19286e49ca71b9c4e886e283db17ac0f685ca9c9723dc00b8019108d38ee37b8a931cb609ac4d84e2992ca31444aa4597804e00942cb4e159c2a1722712cb1d1c2b0f1c0204e0b9d420a743904e0981a203640a74e03816a28da6efc8ef0032005c41f4ddb85960b3c0ce81089b830fec71283f69b7b35dc15f82c103c2039c4954d7792f6378c4ad4d71856202c462b4d218a562e6268cc37f1b81335e2078804942301e403b807b08da120c25d852d120d004e0098a108657004c1954cd58026380a53ac01314e932860098ca09997004c6b84a038026280a65dc01319ad01fe009807e9947004c65d4c9d80263352465c013119501f6009807c807b004c01e40818026020201fc013007d326e0098cca8083004c02048cf8026233a62ec01318b919060098640939f004c4e74c6f8026328a62bc01318ad2cb60098b2c93a7004c4e94a0b8026282a034c01300d126fe00989be93a3004c4e84c4982ee05ac1834b8d81b212b2580c6c70a821bd2546c4e7024928fe2118410916705a40a648a78d8e14c454648a384a2187244dc24f0469225e21e8e089127160468c488b9bca20fa443c17511030abc15982e103ad21ee29b85648f6f004c01f80410baa175c41e85cd8b0219542e646798ae2126c133855f0cf11ad625f84470979099e507885f04cd19e669089b10406091438f455f83be35342de449b8396099e0e389c88323039c08b40619602126a016c1050599004e0c8855f00260b54443402b8796174a00fc5810cd6397200ac61707fa13c2009c1af0abe06440308eab1126394c00a801305ae210c13388a305a620a42ee86b110aa1ccc1ba833711660184015802d05660054009855f03220b5c421826711460b4c41485dd0d622154399801f114e197435a81638e221c1a030c02b005a38a400a8013108a157c0c882d71086099c45182d310521774358884b14d21b6400a8013108a099c45180610b1a19e40b1884e8cf3099c45180150026157c0c882d710860b4c41485dd06a31ac44258a691d721b4a0b1c01f114e0054009855f03220b5c421826711460b4c41485dd0d62212c53485810d4a120c753880680c3007c4538015002621142af819105ae210c13388a305a620a42ee86b1109629a42c0885114f6205403086210caa058c14580150026157c0c882d71086099c45182d31052177435888530e6a007c45385e90d1a118c614416384ce228c2ee820303b22c6a030c6d100bf1a542c8402f832e042200fc1910abe0b4c00f402988ee14b425d401f8322157c16b835108da099c4518015002620a42ec857100be226c4218b5310a227e44248ae5144221543998853153e212c522802b005a00a42968539100e120c44b8163107e06bc03082b309720c3408b8b3f0182007a014c35108da099c45180150026017c44d884316a6212457288530e6a00bc0158029097612f41dd80dd0cf2213c3db888709ce0fcc092846319351ede00a80131732210a33cc0150026099c451884316a62124572805f11360d4423684bb0776214c39a802f0052124c0b1883f09da06bc64e83f286a3017c44d80150026099c451802f00520d44249846f1116210c5a9884910a62b9439a8163107e13b40d78679097631bc2b54679802a004c02f889b06a2222c4218163107e124c276802f005214ac29b852d116601841dd83f307ee1a1433c870486a30054009884f1c760d4238dcb8d09750d460098015109e017c44d855f04ce228c0c8884316a6212c429885514d21cd4399871b100e3a0c42282d5002a004c421882903220adc440887b005600b441f81af0ada0acc5cc8a7d087a0c3429b8539167e0dd414687b706a11c6e00a8013108614b462484e70ba32e6441f41ff81ca150c69c41638abe0b540c84089851e072c101401f84ce228c440887b003e0a3c1468d7716d5018602f889b08de099c4518015002620a42ec857116a621444fc884915ca2884425881510a6220443d801f097e28e407280e103be34844d883a10e921f642c784190801017e03088b302c6017c327864d0abe099c4518191110221ec00a801f00260b5c16a8eab108620fc4228b53035e1b04425885314d21cd45cc856d0d9e38b4369853d083a0c6c3a0405f80c222cc0b1855f04ce228c0c880150026017c29582d71d56210c4228b530d8228fa02fc16300be12240c8855f01123af416381ab8792135a044c0611166)) (q (ReplayFast.packedGroup 6 0x244c2eb84a511fe240c354884915ca11bc02e8ef305da245c3f586a30136025403c807707ea0fcc10780dd097a14ac39f85851ddd1cfe25288ff08de3aba10ac39507ad083e2be890b1dea244c2eb84a511fe240c354884b148a083c5b5821505da245c2be87eb0c421ba4186890b1dea244c2eb84a511fe240c35488550e660c8c47d89e106e609144258a451cd21cfa4f0c32f06620b4447b473f894a23fc2be890b07460bb4045887f1059166e1228372842b15f44858ef51226175c25288ff0d522154399884b148a20542b7858f141e0e8c1d0859b05a223dc2be890b0b0a201404e81c51dea244c2eb84a511fe240c35488550e66212c52282ed122e22dc045887f042a23cc24d8bd317d639a22cdc57d12161614402809d038a129447f83a10746240c45b808b10fe0cbc10a88f31cd2126a10ac099012a087c2528ef505be13b2107c57d12163bd448985d70d52212c52285af00f207d410782150562129447f84c981762d8a252c57d05da245c3f586a3094a0e3c2648ef88a070b4410a82cc89933bd4489857d094a136448184e711de0fb41cd890b05da245c3f586a30ade026c04c807900ee01ec2c0890f16a6175c42588150b1e164c31084c91236158c29b8ee1120e3bec34644c985da2f4c48b44a585da245c2be87eb0d4612c42c28ef685db132417685af0af61cfa176c90f15963bd448984c905da278425286cd1af62d4c48d884b14d2166c36786d90d8a0c3447d85030b0a1c1440286111703052c184459b89921b345d28c0889931a8c2cd8b8111fe12ac1c78ef709912e062be859b00ba124c7798b808993166c35184ad11fe3bd448984c9120611bc356884b148a125c2be859b07362e065c08bf889933bd44898a4d0992166c35184cf072a134425688ff00f201dc03d8a4514d22014059850b120e1b0c238857d0d9e125c485858b17f1166e2be859a8dfb1d6c061459b92163bd44898581121e2d4c4248a3d1096291440a8585100a166c351856f0136026437e8bf909620e6c2c783ed09b21884481868d0c96195c5ab891a97f31614402890b1dea244c2c0890f16a6212c52286fd14d21324366807900ee016c02c807b00ba3bcc5fc81d718792fe677a891316a6212c52286fd14d21324366807900ee016c02c807b17f2071461ec2b3061a0cb461e8ea7120d30f635189ee97f33bd44898b5310a227e42b7809b013202545b086210c060fd45b4868c8dfb1324351807900ee01ec05d80af01a2142c47f8e9f120d166e4858ef51226175c5e244c98b023bd448984c912361b042be890b0a561b3404d8099121e2fe45a944c98dfa160448784c91dea244c48585d70c4230f2264c09b012a15fc2fa859b07ea0fec2648cc68dfb3bd44898efd0dfa17a4487860311e617d448585d50a561a8c78088ff0956139c5ef4f019dea244c295856f011601e403b887f00f61aa442588511092214c40a8a4513f22b9439a8d9f0aca159c78089070a9e240c2378b631cd628840aec15d1bdf37bc2324f019dea244c35488530e6a159442587c914d22a64045887f0d8611c43678c0f186213c420f871f08723bfe3f18464987b1aa44258a690b0a2014351807900ee01ec36786d90d861b14186890711f6052c61e850e9dfb0e3c351805d0afa3bcc37e83ed1df11bf604d80990d1a1bf43494ef595963bd427285810b0e3bd404d809500ba3bcc26f85ff17420e541fa4efb8c1e142277ac6a316ea3bd447f84ab071e3be62568ef781a220123f9c7f306e93bd604d809500ba124c2be8e271de70e3c1dc4ef18d4601e403b807b0a5614dc48184cf09a214c41ca8eef920e142c05988049ddb052c2874ee9976a1bda604c09b01323022565c57d12151e4640a87f4821f128c48d8791056e12d40878acb1dd1043e356884915ca016402e88ff0a52043a775c0bb1759043e25a8097012a01e403b807b08de2eb405d812501ba043c25e8eb1016a02cc295850b120d3ba604b809500ee035c09284ad016a043a773c0790b023b7e0f985ca9dbb0eec58e4dff813202540f782d90449268659389a099030a740ed8e58986b02244794b9d990212ea5bdc39b0b492c361cd8b0d0d9d152631989168947128c48785e90a9128ae04a809705aa04aa513c581134327cc40245498946152429b890b121e026c04c809500ba0fe41fd83bb07160e6c1dc86ad1096212440a8a3d15ca12ec26086970d36037437a86f90c960cbc4d088ef19b623dc16881ef11e617742c78a118c421a324d0c097012a04940658b9d1c291526251890f013602542f18a2707f223fc1dd8a5908de14dc25d44a38136025429b854910922b9425189a111fe11bc25d83bb0bea0fe2251c90b09461fac6bd8916934316bc25a85f51455152625a86a90b5e026c04a807b0baa3b62251c53712162d4c4248ae5109629142a488ef186a3b6c04b809508da284425e8b7b01ba128c546454992162d4c4248ae51096291437584b500ee01ec2b18c351dba3b7c6ff8b5310a61cd44248a3d1096205454c85d70ae222dc045807900ee21fc03d858f0b2618841248ee1120e268448b86c116ae303c31185490c9e3b9602b871f0fce3b8e4d88e5b08ca15aa4d0c05b00ba1ba4597832313413b865a9884915ca28f442585d70ae222dc045887f0d8e11dc75a8ebb10d21fec25d827301ca) (q (ReplayFast.packedGroup 6 0x6b40d781a90e9e1d2c3b28b35015216e43018c349e03175c35488530e6a159c0d788ef09ce23fc2378efb874630c2515c913155e243c2eb86a910a61cd451588ef035e3c0272ac24504960dea5bac41d0ad928ae41080fd09c228aa594c24305212b0634d869d1ca92abe434864b0dd617a475748699042004443485d5155e244c2ee85d711e6243c32a8ac0955f20844348aaf120617545ba853705ae1ae46db8b2896eb20844348aaf120614dc48785d911e62a5c62784eb16531c544778917035e307c5ab4aaf8baa026404a8aaf122617742eb88f3121e0b4c5944aaf8baa0b5c5de4869955e244c434873e969b15c42de486980f201dc03d886916cd2abe5ba8821065e0adc0088bcb11fe1a9477d886f10e62b9c39a8aaf169a358277dc0110d4a01e403b807b1e0a240c77d84891e053c1603c807700f614dc37a86c716cf27544834aaf92062d9c0d78aae9e07241c77ec5310de92f2e00889a096eb2f2c487857116ea244c77e89030a6e1bec4378ae7176616f40ec89031e062f2447f4f039042358406e8a169dfb2dd44898821056e12d45b381af1dfa21cc39a8f018e7e2abe03c807700f6122455789069df7004403c807700f63bea77ec01100f201dc03d86f71df71b1c5ee890696eb004403c807700f62dd25e5c821002201e403b807b179623cc59d891316eb1aa44248a3d16e930065898cb697973004437886d153229a470289131796245c5c98ef98bce31125e5cc0110de2a647028bcb12253006008807900ee01ec5bac6f70df61b1c29b890717ba240a410c8f716ea23cc77c8823121e20844898e05109228f46004823867a15c42ec81e1104616f2410cbcb10413be64108b7511e63be44378a991c0a244c5b6c71516d93be603b807900f623dc58b8eee9deb18b4374482191ee245c5ba88f31dea1b0419e86eb01360264410868d0d1e17fc38b4ef59dea245a3fbc6ad0fee212a77bc28d0e953bd647b807700f201ec3108ef11ddf3bbc48348218c96195437b890f10de15c42ec81e110413bbe4ea873e96eb23dc008809b013201e403b807b16ea192c77789130c021a4434687150c42245c778890713aa1a92778cb1715ea2e4a777cb750c961a9c37586031d5d3b8603c805b100a052c11a4b178a622c5a757c09b01321a44346862d0e2d398e24686a496eb2dd44898a4b180323dc19e807900ee161c03d86f7196e1bec61986c7122e14ac29b88fb120e1fac48184890a12142c207814b10092dd647b833d16ea300437b86c1122e1c545444c018c0223dc19e8099012a01e443787a115ce3abc170822503f22f044818c011cc623fa757c07900ee01ec29b85311206241c244873e980330044778c8713d9398e573860108de35ee76e84ba9af3181426f8a429ad32b9c4378aec987b139454b4bf982962cba5f5c6f9031612f25efc46f186129465288b6a978b0ff43108616974b395c1d34b5b8bce2c725a6c0dd14fd2cde24786a4961b03942a584bc9597112c6bc4a8b95ca28f454549ef892227ba4f0c62b16f51f46437886d0fda29a458684968e7f0044352473d8d8a398a252c48d01b60aca1cac31906e50bb619e89ec841f103c2844115947a270c37c869913d900465e28ef512260454008820f09c22f7a0c1c29b169904ae15880ad18ad045677a8913094a15f448585d70d522154399885113f20454107805d1de60bb448b87eb0ade026c04a83f3077613342df81d903061ba409588ef061a0bb448b81af06ea278419188fa8257025c04a812b054e04920c1c2ed0c5a245a08ac115041e1a8c267839509a203dc402411591de15f477a89130022242c2eb8ab080231cfc2be890b1dea244c2eb84a511fe1aa442489c310a227e442588150a56083c351856f002204542c783a1030616140db81bb100a16fc1dd84d702060b0c47b418390a227e439e844b10aa1ccc295820f096a15f44858ef51226175c17689170fd61a8c2b788b7011601e403b887f00f61614402809d0e3a1c843e883c10b7e09c43a785330306241c30485088e7b083c25a857d12163bd448985d70ade22dc43f85bb0b7a111c1e081b70fa21c742c28aca822b00442be890b1dea244c2eb84a511fe1aa442a873310a227e44258a450a56083c351856f116e022c43f8621049204542dd85bd0776111c0db84d7099e138447785850306201408188f703d2359a08ac57d12163bd448985d70d5221543998b5b041d00462be890b1dea244c2eb86a910aa1ccc42889f90a56083c351856f16c200442df85bd07762cdc26740118afa15bc77a89131216175c5b08621094a23fc51a83a10e7e1aa442a873310a62a7c42889f90a56083c25a86a3116e022c43f8b5b0b760eec22383c1099e1f543e984e10e7a23bc0c1874f03ca077c0088047017a06bc08a418385da245c2be87eb0dd20c340c7818306e92d6e17689170afa1fac3108b371de22d6448d4b3785da245c2be87eb0c421ba418684e111de2d6448d86f316b51cfe2be890b1dea244c2eb84a511fe1aa442889f910962914295820f096a1a8c2b788b7011603740c684d109ae0eec1ca83e30b7616fc270844b04e223bc3a787650e7e28d41d08b3701e22b2e04e88048e7f076425288ff1dea244c2be890b116e026404a808b10fe07140db82211ad223ca107c07b0b5e08542be890b1dea) (ReplayFast.packedGroup 6 0x16403d808b11ee0b5c04a890308de126405d82af065a0ba435289d5120e1b0c2968c5f0ace37ec0d781a90142030c68a8134812b004404a408b8022022c4818095955e1a92045c1f711fe2d9c43087ed15ce219439a88670e66022c03c807700f611bc24c80bb012a0abc17188ef01ce1faa04ac011012e025403c807700f60a9435289d5120e14b47588b73180902663608aec8117026447988ff002222dc045887f11f60c34352846d021e0ac417188ef035e2cfc24c84970ada159c1ba828d051e030420d871f112d043e236810e91f7004402c82ad05660b8c59d80da900b0b746e641f780ba242c0fb88048133017448585fb0132025447d44a18a762b2210fc0d705be0ac20fbc05d121607dc5d5821e83ef00440fb84a10d4907de02e890b03ee00442fe89a2921f2e9c42d48fb83a62ce2431c2e50d7907de02e890b11e607dc43189e3121d218e02e890b0bb6201640b89128f6b091c121820283ef07dc489821f80ba242c03c807700f61aac4258a690d9e1b0c5eb890683ef017440b890a81530b94635405d80ba02a4601891a82470374758410f8176126447f405d8152246c091871100b9017e3da831c80bb017447789130246245c02f8677002219f430c8cb9021e01e403b807b0d6221444fc81f711e6087c36189070bd2103c4878ee1100a275406480b901ea23dc4d78bfc8ceb139c256421f8246004402f8cb91226043c358884b043e29a42c3805b0da60c340eb82b2843f291402e88ef00f201dc03d80bb01ae032447f8e9f19ae241a0fbc9170c06017a04dc0d70961017e02f80a91236026c04c86210cae1a3202fc913021e02a448d86a910922b944258a6900ba23bc03c873d11f607dc47b835700be0b5436782cd05961a5c06e80fd120607d476e84be83ef02a448d8913056e043c354884b002201e402f88f3144e243c32e8ede80bf29a440a810f00ba23bc04c809505be089c36781c500bd043e489805d11de02a448d808b10fe17542eb8b910bba243c48b88f3188a37fc58e88f7079a0f1c48187b70d5a043c04e884b09ce291453488ff0db238b45b18b6b06363432091c1230baa2f92091c913188e245c3588675109629a4054891b10922b944e1812311e60174477807900ee01ec10f82d511ee289c48786cf0d2e1a64361890703ee218a513c84b14d2078451c86cf135f0eec0f0885113f22d342248849138602a448d88b7011601e403b887f00f61a643618d590586241c48180dd0e171224518421f8cea212c534873d11f602a448d884915ca270c42889f9024623cc45b808b00f201dc43f807b0d9e1a5c34c86c3120e087c47b81f710c6243c0f08b4d14720afc3258449065e1c2c6ac89ae90c7004433385d30e0a0eec295854f0976240a0fbc1d903ee38f415f421f8152246c1ab82cb0e0e29cc0ec864b169a243a091c6b10cea212c4288849102a29a44fc89c30e7a23ec367805d11de0b7c33a8099012e025434a86970d3216440e2821f03b2218c47b82c301ba048c05d80d7175a23fa431c0950132087c0ec80a912362d441ab890f0e0e192c5a6481b948a205451347eb9d623bba39fc2df09ce035c656405d9792017448b86750e7e206443186cf00ba245c03c807700f61b0c77746758152302448d405d8152246c2c387eb17921cfc40c885110361ccc02e890f16a6244c37186e7061a06bc1ba832f0e0e0c8c47d867506622ddc35c4bc98e7e2064428805d121e02a448d8b530e26244a5b3c01100f201dc03d86a50d9e1b0c5b348df877e387239fc0a912362f2439f807900ee01ec24084831206237c483852d15de2e644894bd386ea0dec1348290979302a448d8bd31791311e0548c46979302a448d89171792300e38985ff17cb02a4601891a979323fc02e890f011621fc4898b531096214c534873517ca18943118bc918eb03047658c358d2e2eb25f2c05d121e2d4c4298735109629a452285d70ae2022c43f8a0f0b1e1b6436783a3048e1a5c24c80c117931c7c3f18e4e97830b8463a4b1b8a562ac2262c4c50d4901762f4805c955f12342458804944f324424b405d955e289c054891b0222161c333805c955f02a448d86670bda00442e48aaf163617b400885871c2a0b5c4618b3b81621a9258dc5ed1dcd2abe054891b1df2289c47f8bc1120611bc2f68b1b16760b8447b86b901ce1c3c55789170fea1ff453485c50d9e1a64161405d8022026c04a805d0b922ae41e384ed07720fea5d0c7c909e1289e5938a26836f15d40db859096db0c341574b1b802202a448d81d910d12abe1dd83cd097e240a434c65d163520863278cb704de2d3238dc39b0b1d128e5fd86f6871720644318b928153128c48180111876128c48180a90b0e026c04a805d09be17fc71383f907160ee2251c4b5015220842518bc905ae22ea251c4a311de06bc29b882110d202a455782d70e352abe325809b013218145b689170d1a18842b38be517251c6e47f84a311de06bc25a882110d202a432585870e3601dc2ff8ba100360424769471b88de14dc00885ed0b920eec38d44a3904202a4251890f14570b746db44a3815212d404d809500f616bc27585ff1c4e387c1fc40a99456240c29b8913155e243c2eb86a910a61cd441082b710d2193432786eb0c963abc4288a7b10922b942518f010ace175c45b808b10fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4455e46878d0e19f41304f4f83b20784087894e9e973d2c2854f4d89062cbc7a5c5090286101c0344f498f421d4c2bb8c2c986f136c61b4f47864a327a7a0c60509ca0b6c35e4ddb807e376a321cb2d0c863d027a2c4e51e8717fc5e64f418dca1b8c28e832a9e7f29a479546438c860caa79eca7d12b53b3e76786aa9e770c240cc814e9e730c9c19280689e6f1b9c371832714e92f3e1568bcf05653cd62408487090a0072599c6f715262cca2cdc24b0b35090612382409e6726fc3744f31860236b2797c6590cb6005a796cf2d0b0a20a2796c6170c3a0a0432c8eee9e5713bc46d86d28ceb032c33a4f299e5224f42ed898c9e53175c2ee893e9a5b26442ee8942802300446964eb980223ae275ec0111d793b360088ecc9ca7004472940138022004a195c011065529d60088a74994300446504ccb8022332a65dc011197532760088c9c802f004400b401980220062671c01119c531760088c5c8c83004432049cf8022273a637c01118dd2cb60088b2c93a700444e94a0b8022282a025c0110095281e0088a0680d3004403449bf802226fa4e8c01113a134162378d049e4f11cc23a89b49e4b17a432f8f2387963a72790c65d10d217241e580789e3f15c42eb858e97470b645d14f1d8c5a186a78dc0110a2e144c0344f19890a121c01e4f0b81ae3c2a78bc25d05653c56008801910852bfe00885530aaa2bfa789c707050a0b42218c6a3086210cc2584f118022074c70b85a908623af2787c4cd19913c3634e82c29d6b292c75a4ec980223b22785ce2b05623c2612d8f0782ee0cb2782c56518be37ba781c0110bda0fd41f884eb00953c0600889bf0c31041e26784d709c2041a77cc011064e0c9417e806913a6101c2864eef8022006441449d580220b3c2e789d50b953b9e22c8ee189121444385850902d62cea76fceaf09a2120424680da9d5f02b40834e8f86b20c0c140870c994f0684653491b8d32246a744cbb51699393e19e86fa9c7b387c248848f108a1b044204e238d321a5c29b8b149c3f38744cf86c31315387636086c713111fc631687f09b57263c4c1899318b624a25b8cb61038a0aca3f8c0111b562a246cf86970dca0ca4195832318ba1094677895912ce1fc470a85850e121c1c408852b08be19bc00b8cd7033e156405d82a701920b344ad849912422dc44a34e158c3a185c14082348fe300446d586e506462a246cf8cef12ce0ca462e8959065610941868e0b050e19b4706819d03320cbc34b8dad0c3a1a8c2c28811017202ec0648921035e12643f883749c1b004400b80191021382e6d6861a9bff0cc46164dab80222a246cf82e919fe36ac19486e1065610946f4c6570c36379e3838dad84fe08d26d5c62d0dc9367e00885190a360cac6504d2b82ea0aba686c011076a35fc2d285a911c610cc12e806899af1a8c0cf8daa99ab11541c8841099a7040c1684cbf80360422648c6730e1931862eb84711d1d2cee0cb8b3a988f0c0430e4c45850e09fc30c4c3982c21c7a604c143061130161e484ce885b10842168616980707840f381cc8db3212c534831b0db12ffe27c84f103123a22080c10100f92f960ce80b897c714dc23786c110de21b443987ed15ce29a439a8b6b16c612ec5c986d310f60e8c0b083bf0c4a37ba5ebc0f300f92f2e360890f17252f261268298975702ac09a4ba783e2172a5c8c73d15ea33125bfca690e792dee51e87c50df21bd42788273088a2cca5bbce330d9d2d9e0ce836096a31444284816b02992cf60318528967702cc0a64b3980221c244ea8704963f0cc46c94ab58022005c66a4ab396621444284816b085e14a2557c1eb059528c60d881b302da0124094484d85b607d2350c46f109a1a841df83bd0b8a30b2513c35d1105280e2ab8a8293c7004400c8017108910a61fb83f908520ee24eac19d140d0a1614289a2935f041426849a38022280a4d0c0110ab2338c00b8e4b007e00f416844b78bb212da252c48109491496008816700d1148629080650a49246e34e8e0a8937009424d49178072388a11fc6c5047d244e4528d2a92171b146f449038d9636b242fc5d910bd23fe22f8cd291f717646cf41ed8cc207b244bc093112d1516363854491ef1b2465f48f38d923182477c27d046922de0598e0c90ff004400b80191079205e58f8094805f02cc01740958022005c00c88ce80f30044559407792e6267c6b0897e80bb0cbc37b4059868e339a008c011012a240a008c011179623fa008c07700ba242c008807900b2244c356884b148a379a03bc05d0bea242a02cc8b711ee017448588170bf223fc04a890308de21fc6e688ef16fe245c03b8b7100b121fe48182e311de06bc02e890b102e23fc2fc8b7f122e0164522880b10fd22de00889a100ba242c2fa88b7122623fc02e890b002223cc356884b148a125c1cd807891e7004460848b780ba242c40b85f905ae23fc5f18dcd120623bc0d7887f101a1fb402c8c39122d016602e890b002201643108b7b16d521fe03b85668fd72144356454983522cf204bcab510f501ee5228b6a80f3025c2d2407780f201dc03d852d1ddd025e02e8097121507de50f8abc821f03f416a82ce812f188402c8548811704ac769405b8bea169202ccb6710c22a645ff8b6710ca1cd442d87c510c21fb40fb88ff0d9a004403c807700b6) (ReplayFast.packedGroup 6 0x1a1a542c2310c3904267ff81090b322a12084c109085e17a47ff84a907de0e6c2ea90069f472ad47d1840d0c35401e78d8ec9064e07141278309029620d4421883d0ae228d2802c5530cda32c2801c6570c3140062a78cae9fff04242fa8b249ffb067455a43ef8bea0fba5abcb5712b53fee27e87030c2d29de53b8016829b123c0a64ff997be213a0a6c01b081e05327fac97308de25fa7f9c2b3055a0b5406d4feb82ea05dc1594fe585a60ac27e5c95b01ce24827e4c2870e09372e4ac8fbd1861206616a82b08d0f117c00c43ef82120fbc27e8fe703421a1c28a81a10bfe0d9c0d085531b960d82343c42f164a3bcc47f801887df04241f5881909520ea41f78515090617fc343819d03323dfe05c807c90332cc4592801b091e05321f7c10907d60fbc1f6842f07ba0e6c32b89a9077212a428a8cb10cae28143018dcb10320d845b38193024a0b9c463807c9033180c2f4832f0baa31142b78de310c2271440c86990d8a251c4b089631b2e24d24e2c96512aa265c4cd89c512852066369830d056607147578593103221443558a7d12c53abe53e895e9bc71e8454c86ab12c625044ca8de312a5372e1af835d188f278c600c0171c1a364478a488b862629b2343c3670e2e19d61438f7e829b14440b58199029904262fa8108864f3b2415941098212311c24186750dd20c9419382fd1b9601a233ac88b188e3f2c08486870cea3f8c19785d5075217fc42088450d8202042958ff29117311c7e581090d0e19d47f184830e021c0c2a989a907d60fb444585ff1085222e197888a8ceb1a1c6238fcb09060424043835906a63fac1f683dd0cea12b47578a190ac51a1e6238fcb09060424197839b041e27bc7a68b2f00fe20d4040823105fa1ba41f683eb1f92300430c856f0bfe3c54445868710321faa600c84100fe02044f1832f0baa192c2ff8c011e293f2608489ef041e01fc0408fcb165e0bf40208f4d046200fc241850907361754449887f0ae22a1430787050d0e206442886ab15de210a343c5d50b2607143434c4782120cbc5988fc11dda311c7f58fed0e063df422f80191fca3f2430e82fb0dd13f9629585d5108a1b042ff8fe49fdb185c30d86a30602143a7f5c287135201fa623c5090a1a1a8c62341099fd60ed40844feb82121664622839b0baa3fd40d088ff0bf23fb44f18feb0dc53fb60d0801700323834295832f0d8a3f9400b8f150032213c2a78fec9feb04242cc8c450736175410783ed07ba17e47fb8cb5007a13547fa4cb5892232d400b4ff7833201f4248850a9feb213c4218fed97be00727f5c70106cd04267f68feb1f9604241b34ff396de3c52084cfeb1f963fb424189bd0032005c03c8041156a1c2c1978ff10e061c041f583ed1116210c08483609117006400b85d50d522154399868f05163b6c4454ff18906142c7e98fef87da12b27f6cfeb09060a1c4d4807f07da03442564feb96623f047f388d31faa142447f845f1de6019c70548d39662234c00c850f07721a8c7f4c0671c293f9e1438ce51c153f964218b6f10813f8e00b84571ddb12447764d77929635dc49c4021804222127f0cfbd12b62dcc4904fdf88da123c248884f1862210a7eec08706c104262568a171db603440844d179a2e33127edc2df055d3f6601e8ed29faf154c2848fd5891e124404048d38032005c46983b89fa702bc7df4fd1891e124403f4fcf89a6158a7e6c06500ce0cb27e5c1a103322cba68bcd171b393f2635186e905fa143a7e3ce0512893f165e386c912c93f0e19586e89f8306840cc850c9f7f059c0a6406180c21aa27dec95b08de25627ddc5530a193ee651a899297ef0a645fb4fb785c20ab27dac99f0a6e25fa7d9c53712f13ec629b897a9f5f26045b589749f5b14dc4be4fab864e01a26bfcf351afd3ea64da82be9f4f01a42038c9c9f4b18643178c6f18133b24604481d85060da21a2c5d7103a2d32107c48f041d0d0e1a183451361356619486450dc928760f0885113f22d34224884913861a646ac82c3057e32641e0818b14393e8e32c865b156917de347868904ea09342fb82989f432dac24b847112ed3e7e15187509f3b155c2ac8e4a9f3715ec2e485d30bca07ca7cccf3509ba3b6a7cbc4dd1b1a035c256842f18ba0cac7cac1cf05693e4e3e288489b1b035c6c64133826204ca7c8c16902a13e3e1e68b1c9f1715647c54f8d8e22190a7c5c5571345334e0f88cd29f1300fc16847af8f5e0bca7c3c7750269058e3328162980b13646024bd38f362f4a7c2c019079e338a7afc35f01fe0b42791c6711e453a6e32e8e9a99a73b0c1688cd31ebe0f4e7b483d300793b0e1af8ec29f070a142e74f8190a61cd42b543d387a6174a7bfc2790d1d3df60d0845f050e3dee00b801910813de6081848d09ad3dde246848b10810966348868904b20a627bac7830e853dce2078e149ee30b4c63143d587a60f5400b80409edf006400b801c9e7f0c4c6c98f3f0f793db6336870c9ed70b4c5574f698b0600f262bcc5701b63d9e03181d69ecb29a463f4f638b9607c440b4f6183e20d741654f5f8ce219cc55a4ce399c6122c26b4f5d86ae1c327adc65b052a1a327acc2350c353d5662587070cc62ad2370c6e11ea93d5e06982ae9eab0abc06989be9ea707bc1674f518a6e1b0452786d30d5a21244298a3d0e6a)) (q (ReplayFast.packedGroup 6 0x29a47a7c623172535ae01c80370b7d189e29585f50baa263449e86a91092270c3138fb3091235ac4af903b129e2f742c28835020641dc7bc4d6b8c5a30e41188325139a2e0441a4c3993a63d2a313c5d50d52212451e89910d8225b446c89091142212c5228a690c4e1a6c6b3853b0a7a2e4c3698497093226c4125841f1871359e327833f0ded189e42889f9109629a4360896d11b2242445085d51f6614dc29d853d17261b4c1258d670c9e01d43a789b110561f4c313908d083e35aa6b3c85113f2212c52288d9121222846f085bd03be3d3c6b38928872b101c21a428f851e0e5284dc7d321192f0e2ea839b1786042284cc71f08ca06b42b44d378e3e017c69b5097849e075a75bcecb1d6d425629e853b0a6e091437b864f0e9e1f4c8468d6f2127166c42f42458a7a14ec379833f1bc2423c3a7885f03960914125873b04122cfc02250919092270c42889f903c216fc16283bb01ba1352847c53d1add399e73386d2a11b003c0ee83c10b7d422e1d186230b1d422619783ed206a0c8c76a8a870296050c4df8ad113a614541278ff2a10f2fcc2dd83bb0a56421626c8caea10703447404da3a10607544e98da2a107096c319857d0656101c70a508198662562070c0e1122d269627389a4a0ff03d401e507d8aee16ea4d2c483134941ee5bf884aa0f3135c83bc3e309a141d60b58510a0d7120c06c906aa0e727344214dd183be37422cfc59f0211415e82b899ca0e33c6c5974fe39fc627ba204c4091fad2a0e2a98a82a0df0c1427f8b22a0db2b440ea89d2a0d73c6c2585069878a0e62833cfe9095d41960a589ef1c320c142888f1b02ee418e21285289e2b005c78a4e5d8cb63972830cc451911416e20686590c2d411670c8f1a881310240404b3d80ce2cf27f9cfeb1fe53bce352848f1085051e247801902921442084c1470212416c21783b9091e3bcc352503d8a6e25a2084c1090756411281cc3371a15372e6e590388b3340f44ce4109a0b610bc084859900d2050c0bb83048b33166482d810920c13fe678a8ff91edd404e80989649353195c4d45061950a141470c505f808200f426a41478752051a51bc713146d40e681c899aa0bb36444b34a378aa615543838665003122ce4598a36a0b7051c1c7838d1d454166198895ea0af0cf44a9505595d6253a829c1eb05113a8e2478da91d46330c00c4c258e26312a283c5071849407e14c868e98f70c9437445a188b6117c2e943ed867a25420a3c147021216841f6842f09523c6c598cec918f60c9a1f6c3ed0b42120c25680d9028e04245984fdf9936328a598c3b11d92327c03445a1828e042459885a116492cc62ff85e91fbe0ee4209814715a204245988eed073617543018843109e20a441e807f106a00c44008845010201f42b886a9203e212c51a869708e611d45228a690936127c0b086d29fbf17e41cd85d51fbe1e22828c6571f4d413e28682ff0c3916862d083b31d92413a598c42316623b242d0904f86060c1419382310a49051e2ff8146997b021c65e504d90de3302825d03b1b93372453e504985ae230a823c9c3207541162fc8146a08725bc820c9372076252281fcbc70da540f64b18af594fa2bd46194dcb987e372a81dc1e118a540e64b98bdf12fd40de05d81169f1312447c440b3816600f2685cd0b12cd40d619b89609f5b3eb44ce4d559aaa25d2819c5f70c312d5e6198b5712c940c6619860f0ded3a8e2068ea2a05f14dc4ad502d94fa259a815ce0d198a3dea814c2d30559409e61f89669b7714ac6dd42f785ee0bc40c38136a04b25ec5b9892aa0470fac034502192b6252c1988d76a03f3c54618884ea03b018c0a0807f0469051e2fa8146a037124403e4f759eea073280cc3311291402614d8952962b11bc14d8b149fc33f844a348d391a61ba27f4c0ad00793f3e17388c29987185c140861c96b3258447b8950967719bc67243eb8cde08bc30c43dd839e0ab210dc2af04360aca0a3c14720120f74351848315122cc465c43dd87ba0fb40a3900916b22a24374867707d6234e1d8832a8c1f0cf44a343eba0120ee4598806500ce14242878da91eb2330c05980871f9d051e0a386a309060ee45988fe8828f234c59d8b2509523c6c1f5901b2032183c03e81470a22067c05c50198e2e406280dc71720323cbc42088451022210c7e2888aa0331a3c7f8c25504ae0aca59dc603167539360a3807c96772cec7268da90c1f183c3524e4d96760fac1f688d31c9a020c1dc806717ed2cee46983ed0baa2cec25690191fe1393625685d51c9a406629580d1108220444218fc519e1405e2699015820600f2808c5092022143a469c8d30cae2c9478d84a9202a13f430d824f04a20aca80ac109164539362858ff1015e01f2469c1091646155430185e911a60fb48038b3b095a3b6c068883f1022210c4238b8d835e0c4c1988e4c96770ee459880671f9a143c0eb8a379fa60aca469c1091646155432b83ed07ba40044de8b8d11a612b476d80d1146e3e22469cb3111a6186c287827d16760b425c6c065171a0ee2809c33112a9380e16882cb05aa380a808c19b1fa5403e4b2834712a9403619b895ea0170cdc4b250098a2a2c92803c96512aa0cc44e24fff8a561442084c5ff02110fbe764830882130fbc0848687871e0e34247861d188a26a418085110342) (q (ReplayFast.packedGroup 6 0x7f60af852b0baa07f43188f1b20e21494519857117863a020fec15f0baa07f436086ed128615c470288511dca27e455541fd8baa07f48594b13846e01a20fec5d516261754354885113f204242b8815f0baa42140fe86f3210e2d5a0fec8550e66424c8448493134a07f2844c08f01220de27dfcb2f041e3eae8418e811c9a3efa0fec85113f242a42b88d6b109620545178fab125e1f2c0fe4fab94d23eaa842c8550e664214047809106f23b241978b46a10b175442889f9215215c46b5884b102a28bc534815f17f21bcc2dd83bb1dca23ec7d5d07721553b9629590851f692fe6084815f0dee192c1b7c52b1d9209145fc8f4d1bae14dc85042459e3608c484c861a82bf17d42ea815f048a24fc4c6836f0c5a042484886a9109228f484486f90d92429c4b0436f914a237448685d5132e1b041b784130d52212c42488531532303c5348a3d0e6a2e4c37a86f91a7a3b921b7c9970baa0dba772c62504e63b921b7c6c11c0a33c4425884912c229a451e86f9065e2e545a3424582be17d42ea82450c5a0424848836f114224244b686a9109228f47d586950d2e1b244af909b1e723bd284dc6a910a61cd442889f91096291461885650836426c0ae4fab8df20cbc313900c86df18b408490910baa0dbc49b86a9109621244298815147a1cd47d586c9214e24d2847c0171ddd3eae47888c10ae21bd4564864f211d0dbe3168109212217547d586c906de2564853c62d06563f0c3f889d30cee08c484c8f1c86df18b435488530e6a34241b7509b8c9a34de21d85ba82bb274c24c85670aca08dc0ae436f8d5221444fc90a90ae235ac34b884b148a33e440a8a2f10a61cd453d86cd18be34dc37783411f8616ec1b79095887615927d5d0911f56425284cc505061142567028cf11092256451e86f9065e189a7d5c5711c0a2fcc42588511092214c3278815148a29ec4fc8a3d0e6a28bc6b58d091f554246316840708d6146421a508f8ace159472d874b0fc211941d1841d0b1d3eae37c8ac90c5a0d041b78fc31adf101c444c46b0869189e5a38f471f550dbe3a5873713a6159c667823706de01146b781c7041109160af85f50baa0914450890911b2264436086a9109621244298a99181e29a451e873517261b4c37a8ac90aca092c327841d1dc909160af86271286175447888c111121b043558bf310962124326864f14d228f485882450df12ff650e8bfc9cdb1f842324d4d8d0a0fca6a1c0af0565189e2b8815f0bea1754702884b10a22124429881514d227e451e8735145e35ac8548d090c4e25cc36090b120ee2b2437c834113621d2c3f090988c4f381442889f9215215c46b5884b102a28bc4298735148a189c34b86c118be33e469b83410dde16ec2b2843b138134de4248a3d198a215439986fb2126193469b46278e2e38145f986270c96019c317840708d62fde5fb868f04ea186a313c84b102a212451e86f90c4e23ec8534b47860a0c0c0a190a48fff2734427462790a227e485485711ad6212c40a8a2f109228f456486f9214e091653490771d6d057e2ea852b0c4e057c122893f12de3ec4354848910a2212442a8a7b147a1ccc6a189610d9214f445288dd121a14ac5a38c330ffe2ccc0e58d4c9a8718b461c8231064a27345c0883c968f0cbc5a390348fff14f459986f7051a35341388e6d1bca071c10380450e6e1ce46988efb0e3d091629585d5048a222446088f1126e14dc35489391092122451e9091126a1b246a18c330c9e1aa442a8733109620542b887ff0482166c2c847ff8a7a14ec4d8875910aa1ccc4248a3d109629143ff908f00a6002c3e580c31a8d42463168c3904620c944e68b811051350e1978337168e24d23ffc6f70c9e26c43a5871f0f2a0a4473642458baa1aac2ea82450a6e25a424488fd0d9a14ac6a190930ffe07f26a1c32f066e25645a3cf4718711ffe29b89690ae214ac3e58d431246138484847cb90a61cd44258815035e2dd42b6841b1e3d07f629e885113f242a42b88d6b0a7626c43ff87cb1096205451788550e6618a438f8f1f141e06b41d2837f0b7616fc37981fd06f109164298735215e17545a3884b102a217c2b8885113f235ac51788550e6629ec52282450b352d1e2ea909a82bf189c2ea9095121a2374452893f12de265c36086a9109621444248853148a29a453d8a3d0e6a2e4c29d853d0da6188c312815f168e353465b826904de080a5a3c1c70b1a127c6188161168d057e46e890d0e96057c48950958c4e175484a90b39112230447889430d52212c428884914d241dc4fc8a3d1726208431290aaa163189418c8c8ea12b175435490950c4d350e2958949124614dc6a1896882bf1f840af90ad88ca15b2457c585115d32be2448caf09a20f14081905ea13721444fc90a90ae235ac4258815145e291429b853b0a7a423c84d874ea12b175442889f9215215c46b5884b102a28bc42a8733109228f453d8a45215a24544b9853b212a091437690931bc2423a856c8530e6a42b4857c093011e15b2856c84b102a23ec83b85d510a227e485485711ad628bc53490ab8d8214ec29e89b11d961c7a854c1df0c9e2d32853c32f20163b2418183050462075c29282b2a1272154399884b102a424a852c23100d1428e3108590a14308c44e6801ca13f08c44e68846a13b212c5348ecaa0ef) (ReplayFast.packedGroup 6 0x1a8c2c284070c3608cc0fa86a91092214c572873520be3cc47428b2320de14ac2aa830d1a12278c00b8ab51ede3cb436982d108de392c25d887f0eaa2dac018837f1439426e684885711f628847824f318e023cc4288505f8a9e138482f80f720f1421e1188b80a0c7052c0404ff38a321b8a7dcc57116c1367e6cf8a889bb73a1c1de89b5058534de43c8e8096e32dcc4ab482b891e12446ed42f7924229f4497405d80ba0bdc843805d1f7220aa17bc05d05ee42145b8405d8c0601725e1c475018501762fa805d128a267c17b852b132626642b8899d0baa418c7e3880d1096214440a89f9178623ec69b8b99134a24c269bc52b0ae222c448c89752116317c2b2871f0fc6119421f8d369db7139c76d4f9f9a623e7c38c4adb87762b0a17bcadb05ee421c7dcc51906552b6e17b8adb10561b9c33e86e8905701742fa85151056274a4e0cb350e3e1d2c3f181a9215920ae4ce823712ce1b344cc85d512ea1aa442a873310a61cd442489c3109629144c9857111d222c448c8603128a40ec4ab882b07461f2c7dc849f1262071405d8818905720ac62f81ad062215b41ba843d06660cd44e0482b902a1d1c4158629103616441d081c5093602747f94adb85ee017456d4b7195a219f47294adb8c5a428484d89d285ef0174831886116e20bdc56d90a0a14f101c7644adb933e0c340bb86d318de302476484251c7a2b6c4204b7196e20bde02e899f20c6218481641b980160a840dc82f696e317d402e8993133215c4831886116e242864f7820f10812dc64cf8993133a175453e8b7112cd418e02e8b1113392dc6831862118de05d45b850639812418c8508841081a3f5456d50638292418c8399070a0c70524182819d1082124405c851102ea418a850cf7b108208cc5c0509b846230245c08840a13309fc18250938a2a2a22848c46f12914236637865b19c9421e31681091f862a243428394a10b274c27f832520e708c41845069835e030a588c5d516213fbe16f892c969b396c2b3426f969a09bc37b41038c62040a6a0cd410a213dce18f83dc991f189418a8c8e9dcb16147b94b698b0a103c1cc8b6919393b8e2c2840f10f13ade53e89609d1729f4408405d8c060172657c40702ea01a25f2d06517ca005a604c585081e416c72e814697ef01a4764817505692e46695806884c3050c288415f981201a2081c31f052e08c40e7826080bb0174316815f0206258c4cd85f500ba18844c789950c6231bc3178b9102aa2504555852b12c6266c2b8891111c222a42ea89711f5a14dc29d853d071607f42448d1117ed040e0af805d0c6231bc55585f5132a263c4a0899b0206055436086210ae2244447088a90baa25c45c9838b03fa218442d88650e3e2ecc51e87350fc642a45648ee28207050c0aa86210ae2244447088a90baa14ac83889710a7614f45c9838b03fa218438f8bb3215226c202ec15f0bea265402e8103021242444a08caf12c63314437887306563f0c3d0873513a640ec4a98ec705aa0abc15680c9049e41ca657c15f00ba0424848832b1f86274c11889cd1d15040e0848fad020614546eb4103931e25c42958fad091204245fc853d0a7614dc4a0891111c2175475b896310863b944a98caf02060f8c26b4ee58d9215c40f0903b10460a6c3cf87a30c9e1fec4fc874f08e62b0c3e983c09d6f30e419282311d150dbe19f8eb680bb057c4cd85f50212263c4ca894100ba2694496836f12c63b9468b4f4d8c9a0efc2dd4ee5890614ac7d684d917f212bc068905e86df28cc3608525065e0dbc37c88730e6a2694763cb8912590dbe519852506de192c32c865b10463c541aa895280bb057c2fa898f00ba26525fbc6c10ae22fdc3278ee921512fde4d8874f0fa61e3438f815512160c5c294886110b6142c5d987a9025e423411682f480bb25c44cd894100ba2fdc6f6896297ef25044cd81fd0d8215c42ea838b1dca1494033840708d62fdc32586590cb61bd478a886d02923b1a5fbc71717ed3b96360891111c222a419786f910de21b44398bb314d21cd48548ecb00ae1c7c3f38ee5086e1934411895306aa0d4c78a4ee5936211940d485689d172e04421405d93361b04084852b00ba101c7d6848917f214440978d4112c60cdc1898a7d15ea216c32587a90c3608a417a4d418296210a02ec52b133607f44b881090ae2244447088a90baa3eb429d853d09122fe41c58ee500ba258c53e886110ce1e84399903b1b3a254c6a0892c80bb266c36085251d160172772c1fd10de21b45d98a69215242aa745c91111c222a432789b10e3e055429489ef10850e2e311838b211507f647d89ad2161057e0af8cf102be28cc0fe85151f853a0678d8f4c97f31614207906883fb17542fa81fd02be04244d286a910aa1ccc4248a3d125226443608a331b3a257c292832f17f21be20fec15f146607f428a862d1f8507f60af81fd19e318c46378aab9e36120c83580d91fdd07f60af810903fa28cc2ea8aab134a1aa44248a3d0df20cbc2928cf117322482555c6c1134a24365cc892e8a4b3b245a341fd82be28cc241852b03fa3ec426c890d0c623c6c8388525095924360af8a3303fa265c360890d11162582486c15f146607f44cb85d50d52212c53490b1109228f436088a511ba24345fc833f1d1642aa519c62f080e11ac1d885130869)))) (q (q (ReplayFast.packedGroup 6 0x102607a805d15fe26541ae895308121e7c81d86031281102607a88c68773017407a8483132a263c2b885d50cfa04244e2881f0ba22bfc519840907722da459d807f09fa420a2e8c05d183203d433e805d138a1e7c084868512c62654457814d1086180c4a085d12076254c1af835d1e2922be28388ae938b258c463cd8f133522be7d58b2e911f0a6c3fd483f86ae3d54789483d803220d23d3c54f0f4d13fe27f9044857716fc15d87509053079c15f47a789121ffc83c8a83164619947fe467f8906142c7e984b08ba3120c0849005081a0f8c28880af095d141e2c2840f1d4512de351814b0f4e2e021f5c01907d509162838b2281eb03d4678860304891026031906a848b03d4519824507732aac034424580ba407c07a8109170a212c5348a330cae175412284b707721c1c3828a831ff6155420444b7934a120c25890831f7e4044295840f0ba10ee6342805d0cae042480f83b91d0a2c8c2aa88cb081313f42c28b3b07d7005c7f643b9934a120c02e8701111e05347f688c701a20b9c2578f5f06ba0f8c8028016848b26942928ec90462421c122832f06b20d5c1ad89cd0812427c7778dd70d5620f400e883f01ce078411ac84913860b1207ac6030baa017480f8657046a19f4317863118de19fc31083eb096e1ffc35480f5009613b445783b910520fcc24889bd07ad03d607a88af8b0a103c6f3861e896f075c25b47ff8a9e1c1207ac0d3109621245348ae51fda12440a080b90a16037407b80f50a56094480384bd0e7a3ef225bd01f0cae05d40bb82b50d56212c53484b705aa1c1458d82f6896f1aac42889f9109629a440a90071d6e3abc3678571145e3c7c3628d6b11f2256449a894707422ff21f5c62f0c6231bc1908143157e075c75e82b301a60b9a1cac48f115d08d6301823484a33cf44bf423580ba195c1ca86190ffe09440318ee5021208d402580631b5a350a11ac25100c6017432b83950c321ffc7728bf7203e17540698063046a40747e8807f0a1614ac2a780b901ba03d435490071096212453489c315ca3cf469c896f208225621cac7ff04a2018c7728bf70212017480f86570d4626f4301805d0baa0e54354804b1096350c53483eb1fda005c066835d1f9d0e5603181d700ba1754069905f0566206441481690d52142c05c884b10a2212429580dd13f2270c57290211a7212f44b6896f126e252434b869f096d09463ff8bf7021201741288069080e0e543428de884a3175402e82510d52212c53487ff17ee35bc30189c49adf195c80f8ff8938b012c02e8657046e175480f86a910961ffc5fb81090ade1a8c2c289bd1a860fac1978a691fda027400b835d0d560b9c6f188511092214c46187bf14f627e44e18ae5015e142c295854f1fc240844e290429a870174591870718e2331c3428f2c87d715547fb42518ffe2fdc02e901f0baa35bc354884b14d209448288069065a1a8c20390111fb5094680f8657039e3c1482d86190c2e0fac1288d429e0b0b7c2c282b101923fb26b7c7ff021217546b7896d12de256449b85711c0a214442489f9138640ec4a482d51da603d4427848f16d135be02e865702122fdc6b78069046e1ffc80f85d50d52212c5348f051ff3416c30c861707d609441278d43881e350c7f6ce8b1089350e2488d43002e15542854f058baa017480f86a910aa1ccc429873510922b944e1885113f229ec4258a69148a20542b786a30b0a417c414809d0192230c16a9021150211bc4e29007065e2c8c75b8eaf0a5628848458dcb9a123c124e2c46f1be62914540873514d220544e28dcb1d6e3abc7f6908b074216348448a7d1cd2099c49a4fed88de37cc5408eb71d5e2884845908914fa39a44e0855f126920a64228c3f10211ffe5fb805d203e195c2ea87ff00ca055419081430a4a3a5455f832f06b63fb47f1840d081e2114427883d00621ee44008835007a010442386a90ae21c2c4258851109200747fc8a6913f2270c572846f07460e847168a210e86246c61647ff97ee0174414823102060c7c8438e110ffe036c84dc2e7055d20a6084865700d2101c1ca8fed0d0a1c1a3ffcbf7021235bc0348ec90462421c3ff85d500ba407c35488550e66214c39a884915ca21444fc8a7b1096291440a8bf70cae019c118831f210e2d1c7088fa5139a1024422883d00621ee4400883500fa01fc4148847065e15bc351905f21163fe47b78d9717720e842378e6921360a7c22585390cf12fde02e8bf7203f1c446cf4dbb86b642ca5fbcdbb12e625b459e805d0c0624dc702884b14d229f44ac81d717ee407c7f590a0a167006400b884ea1432cf432b90510a521a8c2c28407109e186c79880c90296419405c82331d0a155455a506f81ee00f26ddcb3d0c0636ec5fb906f167a017429490a1080e37a25fbc603167a01740eb901f214201940b5817717ee2afc17350a18d0a180c0258b3d0212017432b90510a521a8c2c284070c363cc45918c71198e3cb627683f29b77180c02e8dbb167a3cb4837c1d71fd53cb659e8ee50cae14a4196840703ae186c1598235019201fa6ddc5d500ba180c354884915ca212c59e81d7203e3cb47f58b3d20a214a43518585080e20d482f80c9029602e44bc8dbb0a21407e7f58b3d0cae14a42358c4b203d3cb65348a450c062cf40eb805d0cae17547f590510a52) (q (ReplayFast.packedGroup 6 0x334e1ae8cd2957716147bf47ff85be3e5a2e9c4711fe509fe33387ff0b0229cc55d87050ab201e42e9809504fe187c622842719a9358e16080eb01d23ea233cc5d90cf12dee0118d628b2f1b1c5bd436f8d820dba133c59704cd2f960a58be49c77024471d4ffd8afa40ca574c3bf15d139260128e489343155c4d048218bae20824e2c55313893fe62ec90a89fef146c7294b3180ce2cc27bfc6a31efd3e262478f8894bf1b1c52f4f9789023e5a7f9c6c309f13b862a78ee09e4317a47904ced85d233b27f6c06321192fe62478bf8829b05341074c05890230127ccc4b51f313f9617490389f8b1bac7e24f7d8e063df251fc38d147d004612f80109fbb023c048837a8e9314e473244018efe1d2425d853508013efe19f864f0df539ce2b88e7316a53eae14883768c8b18ac3224ebf8afa18cc6d185a699530eec75f46dd8dba32a41954f79a04a2542106cebd04193d7e1f486929dcf1dd409b4c7d98fa25a2106c20d09123b9a79ec9311a16255c4a28de31b252b8e1eb830d207d218e21785a4841b2b8c4b2899712e625fc2378aef133e3ed48058cc510de1e8457384bb077a0efc1068f3d12a90836431820c9e7b245447288ad053630b24f0c57d13c229f44a588610f4218ac81d8e171271278653e88610fda27845b5436799860d9a571c20d1bd22bbc5e38f3d15c6259c7aa886385ae20144314f5592b614dc7de8f5f19812b8e6f48ae31eaa0b5c431c82b04ca218c2854f559bd208345778f551e793d7e2be87d09eab15f431585a507561e245e3846d09221f444208ced00393cf6571897512d22f1c4ac8337157a21cc39a85371e5b2e244914f13924a375c4984f0585c63732773c78904193b960bc8193036538ce198891e85cb0b946e64dc3a03225a44a489231b262a6c5a74d2b85ae1ae25a7c29b169d27de1dd846307e1218e2888b3d084a3c1c69585288d7f0a6c710903a87730a6c6c9891e841b2bbc35f83b9041a122416b82e30a16137c45b84d08d7f0ee46f382d705c6370a1dcc3b9132e266481a8eb7178e216c51e8abd0d7e25ea1dcc6bf0771099606d82af05623f3413246bf9bd22ef21dcc20d1bd21af42758dc31056142c06d82b1055e41240e783b881b702bc0b380da841b08346f486bf1bcd138e27188628d7f1afc35e82e31b391afe2718d9c841b08346f486bf0d7a12242678b3d1e0e3ae41e28b251c4e10ac44385288d7f137c10643d78d3e27dc157420d8d7e08346f483d715ae370e6e28ee71b8a370c71943d78d7e08341718de90d790d9e44d861c841b37146f486b309d60d9c44888f912b6259c4b2895f0a6e2f8c7e2820d19810d9e789820d967a3c1c15782ad02ea036c294801b015a10bc21581d7142e29fc106828307ea0d9c04283d69b8b3c144ac46bf9bd21afa6cec961132e266481a892b1b8a3ada35fc6b9153a379c16b8ee51bce1afc1718d9c9e273c146f38e3309d6370a772c89111f2256c77289588d7f379c7198f050d7e370a719c99f1326255c6aa8bc71c65370e6e1895512fe3ed458acb15125d370e19b8ded14fa14dc4338dc312493c164b989751ddf375c4b44ee7912223e4772895a9bcf25844cb8de713313b964b3896512be251c6cfcbe3013136766cf8d9d115a239448a8991133e25544bf8fb50ae23f1480786a185361a826cecbc71b3a264c4ab8d551c6729f42b8829b1c6536766ce8dd78a6e37b26cfc97312ea25a46eb89229a871c3c6cf4ccb9996350c1954a47948e125a75ec7151b3d3a8e26b8f79007937fe7e886a49bf300f450b483d802e20f26f4c5ff01e9379e7d88dec9b3b24e44a589251b3a378e54d903a9baf14dc68b4dad976e0b126b7c77f0ef9353e16b90490d4a3b4c2c28fe88fdf1fbc5b14d438c8e3fca6a0c1a310c203746fc4d37841e393428547af85361b14189873d06621eba69acd3512f933c60e98fe4984f02147ee472586ba1c32132c25b02d201a20bec37306ea09940be872498133f0c203861690f31a8c4e9850110f12ff61988e4a97ef274c36f8b85839e40a25b4c45d1dcd2cee80d86a49647103443c4b1b853637fa4f2c40713c922be457899495570d6c52ac07d0cef124483246458afa416a07ac5f501e90ee60b4832c848b274c3228e8281eb0ee407a805d0cee2bfc122867d18950916119866506b23974122861a8cef017459180f500ba0ee41ac835b1e2a19dc54149c5881a102483a89bc918f103469b467780ba03d41dc835906b63c5433e905b0d4610346048d40877303d402e83b90cee309c0b18afe8cef03d402e83b90e2219dc57f87030f4f09fc78e84fd151119de613805c881331bc82d43b981ea258c4cd83130d8a26544c7857111c222a402e85d5077225c4369886110b621942e187ed15ce2ecc39a908b0cee1e9c4be8b6b08de2d8c1d087511442028c150829b0e3a254c3f18409138919de2ea899b12e215c44b186c506261b4c43085c32116219439a8bb315ce1fb442d88e1115219dc4638c7112fa2dac2378b6307421d4451080a305421c743f189c588ca2c8c2958564918f19dc33e899b12c61b1418986d310c21e843808603128240ec4a9835f06ba3c542068fd51c162cf428448afa076254a204c35f06ba2a0c78a43b981ea258c02e86570772295420487068ba30c4c3628a690f561cf417886211a9d) (ReplayFast.packedGroup 6 0x4ac397820b06a64072105cf971e5e0b842c280171fc610341058fb7056200447f4861b05f629fa105cf97002e052c351840d0a221144797860105c216147d18b81055e182c7f4868d0416285a7d1cf97002e052c206851108a23f8c79786010556004405c8fa30d1a0bec1058e0e9f2f0d5407f8a7e8e5f2c54420807f00fa1cba6d7cdaf1f2d279e23789e69fb325d44a489730d822fec5764dbb88de2d8c3f487ed147a2b944308dbb16e21b043694b918296124404280f319920aac5c08ca7172133260a58491017233245f240f3819203cc05c4f979bf23af4755888e9eff196c1198fa49b7736ec4aa488f95c62c54420807f00fa223a7aad09703ae096c5c04f4b93ca01a25c8c14b09223d2c33b851105f6101c5c8411f8192047c05c4df99b5e2b8c01f8df89d573d547554f7d8c7e2b327aac7130be62f346a1865707d23dfa7a4c46f171d3cc603181d514153aae353812b1cd639ec7554f138bf60b847884ef39d923b3415781d501a601a2755c57d0f122b8c23684911d5638f44278845108202642fc87d09cf715f416b8daf15c617cc3158e171fb139ae2be863320da04262d581090b4d393e5558f6e9c6f14141834c0793462ad46038e4a9bcf38dc3294dc58c3e3f547984dbb933e3ed47274db1877a41f26cfc73510f535be61287131506340c6ef4d6396d60e6c6a1c5f313c1340e2aa8cfb86b61c22665c39b13c13196612871315062cdc85985550e113166555883d17ef2fdc0a58e949557020c2aa8aab028f103c0a34bf78cde08cc03f8585081e187a59bc3591b75091638a82451ca52c565718080909b0b3442682d095c7161459b4261881a0984204472f93c6005c43f90b313462ad400c8f6f0d820b4441a87b910022f8c397488f93c6005c43f90b300323dbc72588350f7220046cf46dd881e01f21bbc6c50d92267a113c6c9053633ea095c12b12c626544be8971044e01747d683770ae2223c4c78ebf13350dde4be899d00ba3eb44ca897108de1b245748337198a21b443787a115ce12ec1de8ae30776358406e88730e6a317c43a87330fda13bc0fb899b06ee18f436e8b1516870b547694b15925a13b402581af18c91b766658bf703a61b743744377877a1eac4b8846f11c22444454898f19f21fec15182a10e321c8459a8779061e361c17a823904560ddc0d4891695c70cdc4ca89111152254c14d8d628f4f074c0fc422782561e9c2b78daf1de507e6113822304ee07e23d3c12b0f4e407c4cd4a11835e2d3c5a181908f4f04ac4b8896312fa11bc47088a90d8a07dc53e853510c237a43f68d3516d62d8c15182a107361e9c4c789e18afa36c23d3ca7d10ca1cd443087ed10b61b1467c83a11f3e1d5c3f084650ada06bc0d680c2825704ac34d87a712f625bc4b0820d0a563af44cb8de714fa154c2aa8713207221844328867189e25443f68ae70e6a1ccc49f833116c612ec2b2828f1cd610ec6e547a7825615bc2b887a712be284416b90250d491e9e3d3812a911f15e42bb85710d361a5418986d310c221943f68ae70e6a2dac5408b631be634e42b2809f1cd6340a3d3c5710ade083429587a7197a316475e8dc5111e17cc57189e105ae383c78881f495c73e5c4bf49e18ae2223c34e869b0d2a3f942f989e1115a2454472899f12aa33145748f4910dd223e4c88ded13251e9e106852b0aa615547fd90390e26313c2b7888f15c61e9c7b74ae38e2617cc57c869b0ade1e9c72586a11bbd223e2b8869d0ade26444a7893d20b2195c81d85d10f3d04ae106852b025625bc4bd896108de2b8c65e899918b21b24662886f10da2b9c6b080dd14fe223c4a84ae392de2584106852b12f607dc6a18996825708340958a1105ae256c4ac8fbd1d7a259458a8cbd12ce2f1c62c8a7f01ba35843fa8a4514d22b8c3fd4b158aa615548198e0c9423251c4ad895911f222447de820d0a563af44b28b8f12423ea44b38bc719822f8c4af85f31ea904ae09590048e6307d470746a18e622dca1ebc7891a9d0ee65228a690ff62e541eb41f788de1b1453e886110ca1fb457387530e6a2a045b58b631be6346415182a118be159c38c81af0eae030a095c20d07723af465e8c590a561a8453f80dd033e2ad4228845f025625fc4cf900b00ee1b240fb412b94fe383c16b8f9708de03742ff86bd09d612f409587f514d207d439e820b14211a8629586a115c30b8c51bc5ff15c11a86350897f133e2c544aa46a18d8a3c4c7cb846f0d4237b44ab46a1853635bc5b943b99d7a08342a9855520721c4c627852b1f5217fc1dc897f12862554497846f1cf640ea1dcc5530aaa40e43898c4f0dd614ac36283b9110628dc00b8bfd1c96200401887b90d423dba1dcc32f1efa0d8413c83b90c421a2a81cd033206b2ad44d18a16a0670d7444143b98e7a21841dc87a108de40821dcc6c510c2219c3a98733077140168028ebd1b8940168028d4312e5401610685550aa6401485950259b9a20aa80ecf6b1a9d406e2758a96a00b220c1ae8fa91b85058e332871102c53ff644d86189ff71c4c2b78657151218b47fd87068f4f1e9c4414b7196e224c2441c71311053fce2be87a78c5631120b1c7a702c53ea62ff84eb17993e5e6f6898096f711c45bd4a1d8bb228726e5c0231b95099e2ec82669e7f0ba479f4f7f8c563ff2415c4891055))) (q (ReplayFast.packedGroup 6 0xb640248224a03b0a548295005967e2482800cb3f125519ae041866b00fd231e4638aab002d2d46042840d16a106467a2814903223c52508ca1112592a861ad81491c3106467b78ddf180e06bc3568aa10321331e1c88cc69ffb106c2b24ffb95563c527f7c62b1ffa169a7f1c2970d1931ee28a863b18f53f6634f82f29fa3186c126868c9eff3dfc4b04fb785aa0b327d5c953115e2d3c7f789409f470d5c15b8f5d1c3219943318149180d27f65a989fd1e3d3e0e16f8f109eff36444cb4f798e22424a79ec48313bd38ce71989209e5f06b41ba4f0f864e0c7c12783089a1f1c4c6874eed8cba2812755c1af12413a4e59f89289cf700bc1684e378aa6155400c48c78906154c336840d118e14442c290629b6f005c00c803a82e306c40b681710959364e2be8d0c97fb2ff47064c57872a420c03f4a9b93da2a6c6c94baf803219ce00b8672956717e45114a7783de0b6c4ea8c62936f315c461466b891e103c5a843d18cd6187a122c0f3048a0f442aa835b18f10f4607985ed07a119ce4d1804111250f4612283d10aa619cc5fb801691d70b8c6db4673848a0f442a980f317ee00642c085ce8ce319cc03f83c711d50f4653b83d101e617842c08a7701e609146fc86710cce0252338c24501e619c47ea8081136e2ebc5594a7781e609146fc8491029629da6fcc35919210f4612280f30b02173c1e88079192200621e8c67107a21722122c0f30b0209125fdc6c117f61bd26ddd097061136be19e89549947116c22f85c8967717b403c42458d4a1224248848f19460912503c27b04ee172a140c27d0502172a31cc2310c621862122c0f30b0209147ea86a4848b03cc2c082450bda03ca122c24501e618e403c4677891e12442e74639828e2cea03cc28500f2281c2e54245848a19dc07985e70b0218e432f85c907a202026cecfb512fe25546b484ba8c73091407985e70c71173e01f80410b9d35be1c880408c7319dc10686390caa31bc04a88cf02863f4452949b787a226da3b4c019155d12de25b896c8c7319dc106801f003201047c188ce8c4f189c28c8f3913a6146c4df82310ed1189e3138639080e413c3744d0385b6318a66bc96d12f2264c7d98db8850b173c14285c898d7116422a85c885130b6c4ed422984520a225b8c2570611128e36084a296730a64126825706052956315857d1cb90e3e1c785a5084e01a22d4d09112950e3e2d4825d0b49083652a8147810602140a340f381e612241c7854f041a137c80084d107922ce43878b7117ee2ad25b8c08515552abe020803d09ad089614a81eb04490e3e1c7820d0a5603cc75e8b71155e31aa664c99f0c022ede5db8cc098d717fc6354c7d9d6e265a635ca851b3a31f46358cbd9e7a259a63ec99f18d73f1466088730e6a21b45348c6597120bda300c965128640ec4aa44e38c02138a1c7c5ff01e6137c24486bd16e23ae417186a50afa0e3c1e483c5023f122435280410296047c2a88f0f002e02e41538b91a1320c225c0c489156613445fc906e96e303cc26f8bee95e71a4c344827b05312abe6bc80f295531f9c2324a8585c62bca541c4df1551285e16d8c6a871f0fdc1c7842893b70d4c557488f8dbe3ce42038eec859f00f401f82ce8ed338dc54242a98d8214dc37c89db16c504562068fd50a1d03ce353812b022a03cc61287131506340c7b7420b83a63eda079c115130225ec4b488d112022264353812b1d7a25fc36080f312f215c4105894b055224e42ec81fd104607841c5864d0c9e1cbc437886d0f4229a472c8ecb0d3e1a1c3a1472f867a1b0464b8aeb136242ac38f8867035a0c6c3e142a992960cf44bd89790ae21b044b488d1120222640fd810305522e4c5e5886110b614f429d87a1147a1bdc327874f0d0e1a7c7938e588d0f1fb43a98497053e0a7474942a98ae21b043118625055221bc43687ed14d23a843698ecb061a1d0c44080bb0d0e12743a983a112351a1e3d0869f08e61c840f38e5885530cf436086f71526325c575864f215626c403a88670e3e1e6c39981ad06363eaa105cdf90d46082c6a740f3822a1a9c0958ebd0afa39ec2f986451a8618ac7bf8f310b4e3dbc0a48687003a12445c880f305523322343c3af0d0e149225bc993129e3ecc7a4892888cf1c4c62741f9853e1c8208ac6a7025604545fb8c650e262bbc2378a830a5615546038b8f1f5235ba08acebd1d561a9c0958daf0d4604546a7888f023e32f4353812b1d563af46d786a3022a353c44781f91e5e047c0a58369002e3f8c70c830508a2004414c85ff0d1907e608f852b02961a8c0bd80f3194e335c1868ec90176104c3978fd8823f052c35184b7214e144208acdaf0d463af475586a70256040c105888f0296045465e82330a22101c0af41158d4e04ac7558ebd1b5e082c447814b05c2180435e85850d4604547978369002e3f8c2928677060a2c94008841308ce14ac663830d0d1a3f64237876903f20ac408f80bb16c61cbc3f48ae516e234e458680eb123d1da610c83f4822b1a9c0958eab1d7a36bc105888f02960b8430081030d4602140bd80f3172233247db81f91d9a02ec18680430826101c288852b0e5e25d44a48c7d12460cf408a876902311cbe2378dbb13ce2d8c01c84490fd22914572880b16e234247bc864f0e961f84232887a841716143518ebd0d4e) (q (ReplayFast.packedGroup 6 0x11bc67c8e2d07421c9c3a1875d12360b044f680e901851b6616f87a6847f0efc11f467386b61c3207cc0f91f6d14d601c80351d5a23421f2c74b0e3203a435a423f8a6a36e203cc061032208fc07985ed00f108fe03086d906ba0f940c886731336018411f86d906b2258c53e88670e6625f44a98b1f125a3fcc2708b808db3199438641078036041a335c96f16a625b21f2c66f047e2fdc3398a2f18e23fcc356884b14d201845fb86730cde08fc5178c710e0a27fc7bf866b14fa21244e1884b102a19bc638870513fe37a413c8283065e122439289551322401c14d85710bae0b0406e870b09a20f941ef82211eb60714851466b90a61cd442489c3109629a440a80610cde1c94638832f16121c144ff8f7f1bd2224447c8965128e257c2b885d7211638b433586210db21b3c5b087470d321e1460182be8cd709e4244868d0cd6118c590856d01ee3aaa584c191155527fe2c080790cfa3112083c3c5020d08fe0c884b513fe08fc5fb812a847f27fc0c8867317ee37a411f8aab15ff1ab44258a4519962daa2aacd8705dd08fe4ff806117ee12d40c8867304c61bac2778aff0cca1c9411f8f7f0aaa02fe05f85d7080336444af40bf8d52212c5348eaf0d52212c5228b6b07420e8c5b1846f10922b946f985390a6a2a044298735138621444fc8a6914fa38b447c894713821ca43a780bf0fbe246c2008dda8aab245445688e512ca26444aa85350a72175c6f3855495ff2fdc0c88673155725cc6c88958954314e473b49ff80c2324414188c78b0221a2441c97312b22524356829b109616042e8467380c219ca200c5390ae211bc25c80e90b7e26d41d084008ce719944ff45558d62214442489f9138636c458d45538cde1c92177c30f06e608e4177454f861e1c7a030c1910aa615540308e371346005c020854f112603ca2f0c5e10af60a122a7c5550aa6018471b854f1ede14ac57f8673032242cc00b804100761ab44258853148a1cd45b585650736118c07a83f48e7b2924847467380c2154c2aa8e370ce519fe4d1889284cf00d460d406180c2099c44145938ba21ef2133c19101e616042aa85531675058e70189de80c306442a7867f02c614ac5fb812b09de08fc1ae806112f609444308a990d52176c7b5893880c306442a7867f17ee04ac35681910a56153c1318bf70cfe04ac0b180f509de08fc15b873d06ba3dfc463884b10a221244298593102a29145348a7b15ca1cd401c83bb077a34e406e8f8900c2175c53e8789132101866848a8108de0d740308c5f14fa03747b5878912860b444c881d919f20224416826690671c8441948c78d5a2e6447c88c9109621244298593148a2b9439a83bf16c634e43a488c68e7b13bc0c8852b0a9e2fdc095823f12de1cf42eb85db12da24dc31582251eb6248c23186ad035e3e0239ec19117ee256461f8972847f08fc39e8a2f949e094239ec26315423dfc39e8039077e0ef4356884b1092214c5228a6913861cd45408d09145d2a8646488f912c21ab442588530b26291439a83bf16d61d242b287291ffa2aa211fc96912e625644a483130d8a4064356829b213a212c424885514d21eac4e18ae50e6608fc17882f319ce06f46be817c945f2c6c4d2ca7d12a9018623786a910922b9404e811d00fe01841cd8394918f047460d473d8b261ab233fc5811bfd19c64ac8dc312e5164e425884914d22b946dc825088f3296425d422988de1e845738753057e36e42b78b0883730b5c7b041b1851608a20c8c1911e36195c77181b9090606c403e8e4d01a202e40ce870c8363164c32b8f45204a064478d851718de11e40d88f79188d164e32b8f45204a064478d851718de11e477181b1037228cc7bc8aab118e2a846db80410952129c1fb447988d210347e842938b02205a0c8c483037234dc0d889bd1e8a3c547bc86ad109629a41f584831db606e469b81b1196a26f41078ab500821c2c2858a331d02050c0c880bb154106c60dc8f45204a28cc32b8f790906020c5fb872500f211e428b8f1b18de06c48118ee31fda0a4c2b7857d0a0a1a3403f870d08c60cbc33880d10172037408689a50e7e3c2c1cd90070b26258c4be8dc91f55164e04e86ad1e52212c4248853102a29a44e187351d6e3abc6bb8a2f0b2607142b2856d17b614e429a808f061a1b4c34b86990d8a376c4a3467189b2133c26883d920cd11e60dc865717ee020c5198483041e142c7e9867f095a315c0a0807e80f3020c0438c790b0201e20dcc5550aa614ac7a2848303722bfc55a8db71732377c06b84e702e204920dcd03f0aaa120c76d81b31e8a153c5fb852b204a28cc32b8f7909de19c41cd83b5075201fc04e80d113e63cf4256856f07d2315c0aa8d9b02820c3428786091eb6337414581b9125a2cfc6b987c083733ca4356884b10a2214c42a881514d21eac4fc87350e66342480290011ad61cf46638e930d8a2a7c0108a350492188c59a87430eea1f5c54f802106f606e40d78721124a11e481c4cc7967e24ba39ecf1f0e7a264262bcc6f00d20a4c66e467189062fdc2a784b12106315c8088671198d40fe78d84fd1fd9408e6379022a0730ef42004d9b8282366a7d1cf290d552a867a28ec91f460c9c7878aa1055e073c0a581b105ce00ec01e8a8c935f13644d74f2383de3c8a129c2530d1940962f480f4844b) (ReplayFast.packedGroup 6 0x1d5476586cf0ace15b48578379083a3954298853b0a7a2cd446a8ef712752bf64978955133e26240d78af58a62307c58b49c5977601824d2c86d0c421f2427882518b0219546d34061934a0184475892480c30534030824519d209444d28e1f15ea2714475891e95eb23ac49849c595da21bc57385c70bce35ea4d2c061048a05341288e1f0b8e33a4338c1af0ace202451e867113021a86575894a8ce306bc0888567101228f44058a69101a1fb425b8b8f118a223447a894912ae25545458cf91c5a0dbc55e42518e2a394c19186e5137e3fac114c16b1b7501862f3825111d619c475e822919d2183c030895b171e251a030ccff19d21a844c0894b05362bac437886d0caa1e8403046a1835e1a844ab8c1f19d908a6674860f123e24c44908923124a33bc14d8aed10de19541144671829a09444758671126224844928dd7125d19c6338860f138a12dc4d2899f12ae259c5e38b1f0536395c3de49a59f8a14dc55e886f10da2b9c5348fe116e626924e2c9c512fd094630788170b8e3ef475e8ff51b423fd47de85a9102e3bbc7fa8fbd102e1a7c2378475120223441288af51bda218429d853d0f4233f2566c925138b26046d0895a916714dc55e8a1f1b71205e6aa801d0b8d1f46184830303323a5a392c32f0606183a2e3c5c7138a25a2307cd0b1fca183a36acce71f960b122e7c33d129905362f3814d003638922e3c9c518cd0d965c4892483e33f94673414d8bce15ec78981f11a56053435b83db1a8505362bd8e43029907c62bd85e71e6207c43208acd00d107c65ad87150bce15ec2e789f30d4a12442908afd0e2638f405b80b108da0eec36a83650b8e23ac0d98179064233a42bd881703e219c43e8895713021c9449847d19b3a1f4466046d587761c542f3857b0b9e1a942488afd0e2633a471e80b5016211b478980831e0a2c1c0f98ad705ae3e5c53f83db055e0cbc459830d0c422c2437c886f10da2b9c53484bb0daa25fa584c99f131624c479f8966960f15ec2f38a2c86cb172c1b28661002d17860a6865f0bc12bfe4ab8955123e36844a34afd8bce15ec2e7857b1cc52b3e298894c95772e2449743dd87ba01a2555c1d500d12a86350895694d718f45634a2f833e15721e1c7290faa11bc69c84bb183600341e14a11939a25c22b1c97f161626222aec55d003a158a505c4330a4527fe2ab84ce939b12644e2c47108de25da441c52d110526f614683331bc922ce2bd8c409107212c4248853148a2b9439a8b6b005215941cd8ca890f3028c0b089c8908313941da88e3090a121c42043e988ee1c9213dc8430b4a09ec1f4868890873d7c2d2478588e2262a1e9c0f707a51da605d87bf0eda045a39ec2af1d9a036412e80688e4b12d46748b8e8e1711dc74646738afa19042d581d51c2a10940344181830205fc16046278c62235c34545d183aa169a294cab513461cf20c8c5e51c2d04ae0e88a0a817f0d5c38440618ff62bf415f401d832200740308eed01e501e668a80c2803b0074244806100f202fc0958b690ce631c20a6c57b0bbe1722095c079003a29e4742814302960c040408c6f139902fe03c801d00c210344ff83c91dc101e600e8061091201e4015901f183206440cc850b0a22101c29481750332067455d8bdc812b03ec69f402b802e1da200ec191003a02fc09586670b0202542068b230c3e23bc0154095803a01840c880bf025631e419786670b02258c03c809512a60a6c0a6899b0ba217a43cf8b06829b160404a895318f23c540cc81930cce258c4be8627080e1a941958879181226fc0bc80bb01a6284205fc01d00f2018480f80bf1d0a19cc351814c8ce71034336819116a226f42888b3d028231bc705414d881a19b4042861f138a102444d84911fd619ca05fc0bf0322407c00e8a2f155605346f48afe829b007405f857d00f2199c2ef8fee817f018403c80bf012a407c00e8c19029a0d7c4f1801710fe20f43c28e8a817f064480f801d00f213bc3928a2f017e3dfa2aac29b1ce502fe55580bf08de1ab4425884910aa291453487ab13862b943998a81134a14d411f8aa105360cc462890891cd20b040f481e7136203a43bb85551ab502fe44888c911f225944a38e0d12be1ab40bd85d7109621244298bdf14d22b9439a83a31c5a08fc385833913621c7c05f8c5e8e4b064480f801d00c231e43338581065e220c51785e90b96076438586ad1096212453489c319ce2692385c46f1122232447c8965128e257c356884b109221545d68a4513861ccc3928b6a8ce722cc7dd409598f2199c2c0835f0129189e7e088790a21007603c8061032200743138ffb0cda10347ea8fd70a222cf40a1814b00d22b3c421462793fe3c540a3835b0c4e19ca00ec07900c2064480f8a6b0e16393c336840d1faa3f5c2888b3d0286052c034801d159f16144f24a6b856e0d5c742820d180d1c2e030870b081a3f5428887a782962c52385ca6b06b6407c03080790f4e392c1ad89e303222cdc356884b148a2dac1cd832f10aa1ccc7348849138611bc5d680170032200401887b901ea1c2c4f08c5894d7018460c49ff8cda27fc38246278c4e01f43088ace93ff10347ea8fd718721b6c118861a8f4f31e4333858106b61c1404a840d164637121f2c743166a1c841f280e91c0d1e165358b528e4b39a4385ca69148a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c5358a14812f006400b8041007617fc81a8e4b1ede157421484e51e8a0fdc7bd83690762025c403848302e2178400c801700762ad428a84a913c62a345678dde8bc3120c59784ad0a4a3f4a04bc019002e10a42ff803b008213947a28f7b07f2118c7b79035012e392a214d0351c963dbc00c8017109e11bc21484eb1bbe2c247bd801d160e241a214c019002e010401d85ff206a392c21483f90bc2118c0798bcd120e3dec04bc097162d28562ff8019002e010455a89a3142a137c07984d5179a1582584c0e71c4635a46b04b078a5a2e3a566c47117622c5a558cb1d01e51dbe2f9876e94d7136c2408c9a83a30ed4020807d010201fc01d85f514d618f41fb83f50b5a15ec27284d909ce11ac43f8f151ede377c7e1851518ba241c0e8852d211e176c5584aaf8bea27823dbc019002e1eda556c06304623c0254dc019002e1be455e8a5f0a5629de7b788070c03122455745ef8aba122400b80190bde137c64d45ef803a14ac78a86ad109228f48158019002e21142f3c62d210a2b42144c2e104b509461448afd01e617bc1448afd04a203ca144ca970512179c53b4289932e25544a181e1140e136c240892f035e0a243c4899709b612044c88601164e2a6c42280d10f4712bc2178be08513267c19e86991f8a0afc3d08789164e1efc4228375061a0a22300c9430bb225540f08cc90c0214ac3d18c3713f22b6a54dc4db1d920a244224a779f1e281a054c4e90151281e54d897e936f38a44b2829b12a91336266819f050926960608498921f1b1c5bd86f491d7096c16b8060917f10bc1598feb0952148a45cccc119de3af47e248a398421aa2415c01102ee1614217838d114601a23aac905003a2462006ca69148a1b0c2388ea70d9e125c1258161083e1c9c02b875d0f9e030c00680a317491b56361800d0142174c6fd867b88860ffa2a7c6c30a9d19c629b852d0a9f255c00e894c898b347443942ed8a621b1c37a403f8d9a096c17082d7007e14ac77684c504a109de4ab8967053626da01fc03f0d9a096c17082d704ee153c12882ed1301153e13b801d0e26153c13f89768a9f179c13b854f1c7219743898c7f0c421a2c577858104fe29cc6518a0703423dba2a7c03f04b60b8c4988c4d124909de01f825b05c60b842f3854f12620074389865d124e11dc338886110ca2b9c39a84bb0aca0eec2318e9d04b209dc348467184b60b8c01f8931003a249c32e85e7179a1c4c63f8621163a0f7c344454f896a00fc12d82e105ae179c0d78567101629a453e854f12ae251c389865d184a1d54383454f901a2b9c76e8cda807f1b3412d82e105ae1bac128803f0dd613166e389de807f096c17082d70d9a1bac12886c105c600fc48f81af0ace202451e854e807f1bac12d82d7098a0b8436682510d820b8c2f3890f0da60c342a7886f0f42160432a85cb03b200fc30786d4807f1394556825b1d720b840a685e7007e0a260688487051212bc2568881085e16a60318526807f16042e5867b078e00fa2a7c6f50c96160459389f3119d131612d82e105ae1b34375825105db12044ef42899eaa2f6a12dc8b91a1e0a2412d84df19d1096e5dd825a84cb0c442a7425b9a1e22ec144825b207a25d212dc8eb168a343c1448fb505da099429b896714fa29a4430879f0fda096a132cb451a1e0a247da82ed1599096e6878b4511760a24176852b0a6e2d8c498896701762d3c4ab82b110560994157825b1e0e142a176c2891176343c45c8245098a33a2154c99f0a622622144c8bb11720a2415484c512d10aa645c8d0f05120aa426f8980855316a42f388b9168a0a2417686c10fda2184369830d055e0aa4262c5e7163a160426242a9948a202c15483648b5322e45a288bb05120bb436085a90ce209144e680bb055e23ac1868be706c919c66f6895a8b53137c45c44b7925238e475742ed89be25fa144c8eb051101ee03d87f48553034c0648581163a19546b78c9c851305346878b4511760bb425b84b5051216a44ab891f0d8219c2144c14d1a1e2d1445d82ed096e22fc2b381af1262248c6f6892105523dc40f78f5305120d547928ab4855302b44618a7f01760cbc15448bf917605342f38d0f101a202c3f68a6914fa22fc4ba896716c602ec2c086550c720ac453b81d6917f202451e86c1157a0cbc63180ad14fd12de25a892f12aa25cc0d78567101a1fb45738b6300ee02ec06e82b1055e2adc45f42ed896a0adc25b82ed134a24ba176c2ed12623d244ba42ed856e1b0458382ed179602643f6892310da2dac237858907712a6e54d892e87d30fa44c54b07901a21bc2b38099035e247a54dc9a512a926de3078957133e26044988a9b12cd02b646180ad136d2b3e29b82ed85da02624d2c99f1f6a388c4d249c58a6e26961768aec8eab281412c835b08a21572176c86f0f422b9c176467b8b9219ec1fc42ed990e0bb2030c06104a2137c75242518bce018454289c51c3e2bf412885811eee1a92128c5e7150a094448f8923124e14c458b8471134a3bc2128c5e7150a05340d7875512922b3c4a684710ace202c53487c90d9e13c431082508eab06bc025875515ea25aa3aac33d035e1d5458b8a930dee235444e8983120a2c1c2b6880b102629a439986cf1c5a0de4311826b0e5d2c1e2318bbe8eab21bc436887310ea1fb453487350e66) (ReplayFast.packedGroup 6 0x74483818513c61b0c3fd88150dd600ec84787b9006229ec4fc81c11b0604cc2b885db03c22ee414f829d0abe2b0c224837f1066194a0e0c019002e025c78a8047106a15c400e8907030a278c36187fb102a00ec84788fb14d229142ed88010f7200c40e281c70382213c09982b7172a2f3a099cc07026507063618e9f2116125c1d0858d10f21b5a0c2c62d0032005c02388350076423c04b8f151c0a21543998849138616bc0c281c100762ad476982d51bbe268c168832f1cea2d7a0e0c0971e2a00ec84780170032392c81d881106463aa45e780bb175a213a0c2c0470076075c1948b5e808f006400b8047108a06140d3c3231845061604b8f150076423c00c80170bb61aa40238845030a211c42a87330b5e2ad44d182d11da60cbc16a8ddf035e0dd43888af0830b006400b8811012e3c5401d908f0bb61aa48238848808f025c78a803b211e176c00c80170d52212c5348e8b0032005c023884f003a241c04b8f150076423c2ed86a9109629a47538a451d3e058436186cf04961ee440084711862107c59a87750e861f343e4858705d22ffc1c083a6808f011c4f18133180e0adc01d8097030a0c340d381c5179d069e18d803b211e078404b8f150d5a214453d85db0f6a214c39a89f9109629a400e89070032005c40087b90062080c146836b06e2365c34e8bb90b7e31fc2248b751381061601d908f012e3c5400e89070d86176c5374133812e300202ec8491386078442889f90bb616f434e82c3057e062c2bb85c11bc229ec07380e9122e1c646f88dd0808f006400b81d08077011c41e80971e2a1ab42fe88550e66011c41e81d30032005c221803b1346088c11082df051637946ef404780ba3dec00e8907008e278c04b8f150d5a212c5348c7f0886025c78a804713c61ab402e8f7b003a241c361909d002e006442a87331092270c42889f9109607ec02088010f7200c44d186230b361d0c59a871f0f2e224c3db887f0ae204cc1898811180e061414e8828830b15c441787830f92073423e8a350ff60a7c38c837f070216fc2dd84f103d2112c329413386e60a44100826b0b79011e00c8017008e213c02e8f8d1ef5011e0fd8019002e0e7400c8017008e204414d805d1ef6007448386cb012e3c540f18471088620043dc80310d5a212c4248a4514d21f243fd89c3092e0fac27a84f10ade2ebc1c28ce707fa105c43f81c10ae204cc41e82370c663852023c0971e2a078c02e8f7b003a241c23881fb0032005c3dc803105d214a434c829f053a2eb4356884b10a629143e48a9f092e13d427881590702246c39187190ef21d7439b81350186011c0d38185023514a600c80971e2a078c02e8f7b003a241c2388017175a1ab405d884b14d214a441a85b9108a0c8c7ed8b991bbd16e623886c31cad14a602e8f7b003a241c0e98ea9056627a44f141e383f6006400b81e3073b14a442341e38032005c02e8f7b003a241c23880971e2a110c40087b9175a1ab44258849148a270c24b81e310221b2c0c1829b19ce063404f87fb175e0e1443f852f1369078e04b8f150d5a2154399805d1ef600744838471175a02ec00c80170b72211422181e306ea0c8c1ce41e385d2025c78a86ad10aa1ccc42489c31096291402e8f7b003a241c2388bad0176006400b8443008220043dc80311346058430081e30d320afc160818d013e224c43f81e903ce14bc6ad41e380ba3dec00e890708e2025c78a8bad02c21ab44258849138616e42218019002e20043dc80310bde14bc0f14601861a110c1218379073b3f6c0d78dde83c711c452284970f920e7420b84f917fe02840c487790eee1c844d8891b03c60afa2f7cbad02c220043dc805e8b7301747bd801d120e11c404b8f150032005c40087b90d861ab44258a4514d21f2474f84971d9629f436786d30496107c59a87750fae2ffc1c0867a888701747bd801d120e025c78a8019002e20043dc8031065e17bc4f186c30d5a212c5228a690f9216e442784711d4e3b2c74586cf092e0c3418c8c07083e0c1459a8339067604bc3a58dfb0886174a2dcc0971e2a16e47b78019002e010455a8f3514c600ac6908dde8bdf01747bd8601065e00742f7460183f618022dcc32f00ba3dec00e81fb0032005c2dc88450bde18062948bfc8bdf005c543862d029e05ac56845b9956a268c2dc8a4917f916e602e8f7b065e301c19c833b012e3c5402e8f7b0d5a2124572884b0f9229a400e89070d8611dc00c8017008220043dc80311346224c43f853f0e9616e4186831906360c1459a812f0b9b13e420c86ce8b73025c78a805d1ef6007448386ad109629a475342cf8032005c2c088ce80bb025c78a86ad1092270c546869914ee1bbc02e82bf002e006436388070d2e285447986cd15ca01044d185cd10fe16e42f784bb0c023dba02eca8d002e0064363880714ee1bbc04b86eb142a23cc42a873310a61cd432580411346211c659805d0c5a0b3c16c8ddf035e0de4760856a951b212451e8a15151923ce00c801713c623cc3608849147a2a3600c8017156a268c57586f91682211a53bca1514d621bc54c842894d72ad400c89a3002e1bec197833d05a2211a50ac019002e23ce29585370a6229da11ec2f911e608f411645e18efe214c5a945cd8bd61732214c0970d5a3c520b8ce9f16f23a9a04bc019002e)) (q (ReplayFast.packedGroup 6 0x35c0964a2789ca2fb2512c4db152d19c6338894a94330d6c00b4a158ad6304c5b946499e6e31743248e82941b19b43378016941702ec67848ff8b0229cc61581a111fe1572408c33110212816298896a93df260423b898a84af17fc12b49e98e6a0d92421c967154224c212bc62d04ad02e605c807c8f0b1c1c0d087048ccb005c2ae8665140903fe0d08706807b03fc01e47158f0a25d213dcdfd1305095e38a86e30dca05dc35b884300d2095c34984e507be2ac413d48438e2a019c2158c4f15e5095642182550b4d278e2fa8f7c8e9b0f143a645798af21fec0df85be8dcf1b9c50586e4898b131466249d99406289c5cf801693af034c6c549c1891a1e224d1d03b1309246e1b38c6b147d23ce0d0855c919f17ec5b2427b8dc6346c372425584f6095414c48bf85321a3245bc0d3111f0b541574673917e1ba2009cc2f0c662a24512801302ee19ca066c0cd00f9221e32485d090ff117c2ae484f8be634aa423caab055921161718f568edf15f43b7483d88b6067c00b483580822662419c59d096120be32c865b002d20a62468b9a84470214111439f8e3a0e7c38f48118536388467344d585360c844b2411f823e1354359c581091a1a9208fc08704662e441818353050e22dc35982b3055e201c352811f03ae06342c284db00ce33941228410900f1a8c2458489084f186430f84270821047e04386a509a6075c0c68585023e019c2088ce48d672e44119830306a622dc1ac80af01b6120426d8b271fbe283226ac4d5055a0abc84b830306120664403801689ab0b5c26a909705661234352858500fa3fa405783050d66005c0d08d5c8d6702141b4855714061acc26844d586060c243da8199116e005c2ab866d14061acc26884d50d46115430f4807815e059c06d814f0902136c2a68d4f1dbd1236246848b00f9200635187eb9d920a9c25687dd885e12ba3dcc3531d211ede16d8c6c8f6b0c24181819906d11e5e3a48565026a10e43ee47839aea2c5a39bc35b06b2005a2acc559002d033e067807c841f083c4f7807c8e6326644ab89452076259a36ec2d71da6020c0ce87308daf123c52946778afa19143158a550c72185c00b8fa70dba12444f78c3902ea2f921a4c64f06921bda2bbcdf718fd121e2bb8d22890b121c242807c8c0f0ea41f845998b32266a2f2c4d3099a133a2d0c01703e61682142cca3050901fe2f2807e852b16042138cd50529164e29888f687231b3c4cf42978922123c03e40818342275a03fc57b1e2101f603e808100fe005a14ac6070b91010602086210c5a267c14a896720f60a5a14ac0410c5a267c637862f0c4219842f586550b020a5c4258a6918fe262c0a182950c3e08cc2928369034219dc28842958b021954316899f0c4218347d28294852f1ab44ce4295933a262c031ca4f18fd010602086610bd619542c086890d160a2c031899f052e0a542108616852f255c4b3860f0536164c67042958caa17ac020868b052e01a44ce829505161a242c08617089a005c09d86ad10aa1ccc1c8832106090e46197819d03260de40d7893105be034c64140638caa17ac020868b052e1a242c086190c2e108403485e70b9223bc7fb8cd4808317ac32a85810e2e18b430c861703da179c2e48c6b002e010403180670cfe084c3528f770dad018e2f587170c5a160432a86190c2e179c2e481ed18d6005c02081d90cc2255c4ce8069155a259c14d8a5b18a101061c880410b020194031813919aa23bc33b851b111e27c236bc9810c5a185c4ce80691f4e108c210898b19d20fd423b89d88cff1954032862f0d1a10842dc413d827a143a330c1ef0bd6179a300c6610cbe005a2f7c3cb19a1179e2c08a2c8b7b17ac0f945b98b023272294c99b17f62672221c4b7132110a652588f687d70b5468f435f86ba0d7c7918016873b1f1442d43858bfa3e0a1bfc0491a4a03f45d18195146100c67ce85590aae00c2167c6f504e61be2146c35f002d0976613870708be1c220c2c7150309088e043836884430b5c15741e38822186a0e8c92b133225ec4b78b0912a1063612e81d6830b0c8c3738c2f1942018c44340478646011a0aec96b16c625da023cf3b1da900ee51e87c51cfd00ae2988cc4802f00ec7bd8019002e0104015867f10fd00ee2148849147a00ec3258a1514d500ee01582cf10fd00ae00c8017156a268c01888471682006400b80471ef6061436086c70d922114403881100763dbc24485e7005500ee00c8017096a0634427803b211e025c78a85db008e3dec0c286950d6221444fc8f4d00621b2440886c7100e1b044228697108e214c39a884b148a20043dc8ab51346157429b82d10c5a3be4374815d039b3ff424b418d8032005c0238f7b030a1b2440886c7100e1b04422848318f6157461c4185812e3c5401d908f0bb6011c7bd86b1109228f454d4031812e3c5401d908f0bb6011c7bd86b11092270c51e885113f2212c5228019002e010440087b900622ad40f0833d19020b1472c86990d3a1a7c14f8aeb030a1bdc2df852b097206343278f6f1362135438e837f09b2125c42741c183c201620c2cac90c9a111c2e041338d3e1a6c2ed8bb90de6365a023cab5003a241c04b8f150076423c2ed8019002e1abc425804708ee3dbc238884f00822862023c0971e2a1fac00c8017012e3c5402388350ae2) (q (ReplayFast.packedGroup 6 0x7840738b3b1262176448c88b111d225d40798715131609dc0548185133e387c04488610f4b3a9c142c30d023d039e57080e684ef33fc408425381ae38ac25783b11d91039e4c0894501ca255c4cc81e1009624c40d780e71086095c13b825308c611ac7648b47065e0b1440787a484a717fc079848309ca389c76c83f90762021c111828508ba3b2459c87b504a63c6a421c9311302255c67489ef07d2210c0c2899e81cb264c4cc857105ae2f7412b899f144e2fb44ba881701e62ec427583b919d22e2c49840e1901a204c57387330052039475889bd01c12f762468d4e97b716045ad4bb197622f1a2e9c3ff0ba52f2e12b899f12ea29145348a7d015209144c58ea7173e3a7a5e4c0cb09592d6e16b8b5a900320045dfc07d0565116630c861d08b210425ddc30306aa0d4c00b4bb1848a387a1afc35f1a052ebe04380830aba37e203dc07b1b710b7616e8b2c975301f41574ba58b0601f44614a1f9076287c5864a658b0601f2419c833065e29941074ba381fa3b4a5cfc0bb061a08825c0c6550c312dee06680b8906b161c3538cd90bae20d24f8c9f11722142c2878b7988ae005a4f8c14913e120ce2418525080e18bc289850f0a0e052a140c28117921a32194cc5d065231740ea82b318ba075428f8a7509522de2324c6491066317428a86db03aa19cc1598b7992b616aa419c48515a229d432380d9064e20cc3524b698e0a1c1c1ac82ea96cb059c5644b5b8d4a230c6b880b11ece3b4250cc6630a87286438440e588ee150c07284bc825b0b7c0964b51868232525a7c31b14dd181e1e286068b7716fc13885ba8fe70b5471546bb8fe61b4a018c713184a280c018417f8a5a05fa2acc471077105fe425884910a629a457287350da6092c0bf42eb8aae15620bfc7c908ee12f435d8567215e1fec27a817f014e2cd41758f86969b03d43444b4585220de2142c45b08aa142212dc5510a9a005a07dc2d704b503de24684d3099e03ec07b828496830e6c666454b8a962faa59fc4690d112c56430885b153228f435686f90a62261a564c0b3032e053a2a4c5650ace10742a44a259592193474c45478a8e0d0437c48ff877600a213fc27f11fd23ce22b88f28153095c4b2803f01511f960ec85e6815302a4079895d12b22c543f24a178bf22b5a054c0a9076a350a4adc57f00f91b563898ed6815302a47a286d481532cfc50b895f12ce1b540548935168225844a381e10bb2256c4b3853704ae2c8c44888f90f422ecc7fc8a25190203ac0748917158502a64a3895b04ae25940548acf12412d064b38257142e256c5918537209a2cfe36a8b2f85ae289a512c961128e07844b3860f167d285e36a895f04ae2c8c4b38961142e251c51289350bb2078426d84810c1e2cbc56183bb186e134c29580dd167f36b46604b2f904a27e42e28871058a34bc6604a178daa136c50b86d50902353a4e2ce2313891b564ac80f312ba2cbc4b385310da92cee2ff8a84966f0b7451b4b2f965e1c4c2ff86b8965f095c079895d12b22584170893512be176459184710ae2224447c88c905c60b5c490894703c202244068861162a3192044c7ed0f0e1a1c67c8499011203043a147cf8f9e2592596c4e90d792c8e4b28377003a236a58dc6971df523ae225826b0e951f96249825712ca00fc07986d512b91f3e448847109321b0c3698161092e1b3c20f88f904962cd43eb877509e20e0403946d588e2095c4b286c3112223e401f89610daa1fa452287ed0f8a202c4308c0f09e2159436986cf083210e41258dee8dab095c4b28471092e17fc36186d50f9e216c43287c50e6a13c42b28ffd070210e41d3c3a7190a11923e7c95f12ca11c424b839b1d3e1b0c44888f911921b4c367824b02c2188420f80570b4a1f3c2bf83a71e0a02740078c651b6a23aa36ac25712ca11c424b8e9f09261b0c44888f919f20e843f28ecb1c5a2cd43ba87d700e61f24405886d18ca372c7d4854512cd01ce23886c309ea13c436a813500e60ffa3f2c95908e2218442d88650fda1f1439a8e9f092e0e8c58a84f509e202840ac8e650aca04d421c84650fca1dea58ac5310a5a259c626895a960f03045d64af78d5a212c5348a51083e2e4a3a0d07710421d0241dc34110752bce29e8b4c801b29140068e9e95e30b64270837e956b160c7f449c980fa12c2475c023139121e6011887887d32b3c1f441f1856e07c2030c28900c10d2636483488527199c14941078916041a2dcc6550b71054e14488ea81a3199c5d4407d81a201f209fc13f00f904e609c807c828b051403e40c7818e01f2065c0cb00f90326064807c8297052c03e40b7816e01f2058c0b100f902be057807c816b02d403e409d813a01f200dc01b02a5053e00d814e8217006c0854ab1891a134a556c5331cc9154e04380830aba154a550c9730d8625aa54dc9890a5a25fa546c477160d29de05d8e9e94d736bc4cf4031806233ec04b4a63835e24ba529c4e5095d29264b9896b12b23cfc49149f393e62c9c03e4141828201f2518c0cd055d0dde1bb8bc712c911e62378478945b1b0457b86f88923144436b849100f9011e0ba8c5d0a2a0344127804693a315c40f086d310c2219c2e18bb30e6623ec5dc8ac306ea0dcc22481ad1bb9272627a84f102b20e044e446e3965a0c944e88c5d0dc503de07b8f68825b) (ReplayFast.packedGroup 6 0x13e4708033006a06bc0274207806e00d42604119806e046446280350bc5046600288d1091a046400288d109c2081c46082d906fd046608c88c1040f176c04c8037006600e4357885114f627e41038ac30b820a2c46c864b0c56351208cc8bd0d5a214c54f8037006600d401c8a390232282c46c4099813201c446c40998132238401b80391471178e19e8a5b05891306428884913f2270c7868d6a85bb0ed44ad84ae81331c4c03888d9000a234401b803901322b0c2ec8d791181026612b88e511d2207c4fc8a6910e2026453e88c881330014468848d04ae2394360800511a216bc3528585013223542988b170df22314197901514fd02660798833029601f42898f0f1e3501c600289c111a1001604c88d508ee00d401c80710a5a130c3fe8773000a23a40198fa91a5222f2038c8e10132235423b8009806a00e47434007861a01ba002c09911aa11dc01a80390a82130c3bf88531b0200e404c88d508ee00d42a084c30fea1f2453486c700e20024003800510ee095c47284f109ea0b7463f86d30c4a188c0ad88b485bb026446a8477006a00e42a084c304ae23943fa87c914d221dc07ac04d0d8631fc36984f109ea092c20c815b1b7d026604c88e1003a23a401c80350a6e296426040998b5e03cc00e88e901ea14dc2f18ae7101a21bc04c8b891179026612b88e505ba026446245e3803a23a429b80350072130207ac0f50bfe238207ac5af0d4e03d446a84770baa1abc5be8df288a7178c2bd83cd15720fc4229848d0bc907e614e81f88fcb1a8c5ad47c1897625da0a0c297028202e23aac1ef1ee20b4c55b89d5156a0aba09dc8db0d96262208dc6570c2d024e118814502761014034408f810602145dd87b480d7095c4c340518fbe0ffa026c06b1222046c028890501e61f9448a875511561f04480804d11e22b3c409405191561f9448a87c1120201ac488804d11e2023c04984ef0d8611dc0288a150ad223d4406880b0fda29a47a088fd0da62e7c4e648ab91da01ac488804d203623c2409cf4111e91f96035825712211f060358911009a23c417087e48237046c40987c111f9204e03588bb12211f0602688f102361f0404780930fca2404028856b101a204c57387331ac2422406e833d1ea623d23f2c04d11e201ac63689108f83246403589111a1e046e0358911009a0b84478408d865212c41db832b056501be0e982ac80db04fc034406b8fca1ab2028c52d0a6e1d52027caa7023501363e0891100d601b4027806f009a014404689130bb61aac3f2c7e510a5227e38786428f831f0412b89148f8301ac036804f00de0134028808d122607ec3e08fdd21120c34189832f11f2227c47a833d123200c438987090e0e329c43f489f9c1e07d4043827d17751f063e087e58e6a42ba319c3a90955024606e80b8811b17a42c0863312220234484862b13c20e6c3598ac71202294447e408d812218cc488808d0bba17a43f28e048c6718cc01f8914908718ac1b54633908624242c085e90c6616941cd889f12220394568832911fa2944414890081cb355c0728e6b1b45227e2c086330b4a355c0c28ebf1235210e12b89110bba17a4048808d0d561f964288a7b0fca081a2e8c6190d16189c13a8298878315f42e841dd9bc207745618449078116b671785668b3f1b4c367831b0c461d1a044c5ad0b3e290c04445ad8c0a02222cfc4e509be13ac498815301e6210c6748b891796202a2cec0b309ad13ee47088a913650e0e2be900286d716045c043518706352a101c6611e8203ca0c8c1cf056204ae593807c821300740958109011215f43158e168213064400e899d133e0424356884b148a080c34b8bc70afa29543228f7b06aa0524106852b09f613f427f825b145e25d44c08faf175a11e41cd80bb07760e6405c4203803a06444cf899d0d5a212c53481090da60c341018a550c8a3dec1aa889e840740b44cf41d5862629ba095c5df0255064614b81d5173604aa084c01d032204ac084899f03ab274c28d81d50b3904ae00e80f50b3e0222084c57d003a06444cc8957025626747988f1b12ea1ab44258851148a29ec3158aa3021216944a281c50736176c0f0820306a2125c34f836b1b2d04ae00e8089025603ca0c8c14d032104ae78d85170255064600e899d0af6177c7988f1b0d5a212c522862b0b4a06441cd8faf079a39122cfc5fb01e916762ce8a750b591676217839b003a14544ba859f0af61674079899d110f0cac15980bb15a9167e2cf888713a5227e653820c908317ac07a43f389c20fcc1fd83cd01e9204683780b881371214194809a901f0f04220844709e11fae2ba871585421d420b9c7270e861dec390838117fd04f614b817702e604f420780b884f709ec494894f115625e2320cff90c9e0cfc77443b39c3e09141bb43679136021c51f40e796d60e6c2b289f71b7103962be8d570c660d9c2d28a3f07660eac043889b08b1022604485f901ca13941da889f10823ae432083fb181a11ac55540e581123c14044814d01e61c544c58257133e2ec44ba85f912620394665849681cb06bc4cf8919116229143f6880b10c2159c2b68ecb0da60e44297831916ea37ba044c08904ae00fc4cf4089933203940738b3b011232f412b899e811302240738b3b09be2fb413bc4810fd6047a044c993133215c40728957128a)))) (q (q (ReplayFast.packedGroup 6 0xa2449d86a715f234ac35b8927129a1cbc0548917006214ac4bb8f4910991cbe6f18b1e8717095c01f898880df05a43dc406b855e0ab484b8309011e036c0b3814f019101860308ae1124d018604486a700d626240308da101510186030896b165e0224030896b00de0a244a684e5144e0b8c13b89b1124d0186353806b071625dc6748493011226245d8884f129a01bc4c1889d00c226143bf8aea871702244c484931762213c4a6806f13060a2449d889d0b9e01844c285710bb207f432088230716193444b872f061a0c4c18d886f10da02a429a87ed0f423a8408f875b13d63204438811101862a42073c7ed15ce039a427c493051201bc42785ff15ae353c27587e4909f28ac249828900de2f6a144c289187a25aa144c2892036249a144c6a7051201ac4c4428988ce213c1448984909f2a5c26f8ce90d9a387c24985c705c201bc4c1857107722e2a2fdce890ded01be427806f0e2602222f9c64b1cdd01be782806f124e23cc37585f3131217ec4a683e912ee12043c445fb8d4e272c56b406f8dd617cc493806f12d6054c2fd82d70dba2ef47698cbf123517ee4a68b09138225da037d01b124e17ec47989890dd6387c1708bbd00de33a4186891891e71a9c035484f97e2249c42788f3011229844d8c9c512ed213e427894c923702d43c44919835e2fa248bc0a9184a2864382484d939625aa41fc3570e0e117c819883f033e2132479c57d0c56245c4ec8aef11e621fc381819f14fd245e4a68a6115de14ac4bb8ab317e225ac7a4892691e71c1c47986169073175c3558851109227e44e182c1057e209407581e91b621cae2f188390ca5197e04380830ab913366b6872b145217a432f84cc922b265c68b892a92271f4c2f8444fa02a3b4a1dac07d0dba32fa10ac3b507ee0fec22782151b823432475c8eb07fd244672885609203035c62e86df1201243e2ab8c04921312046e94905810e198c45f45a980ce16a2480c2df1f2923f61ab8e7b157d23e603e84ac91eb12145cd48f197ae02e2476c55d002e3f24384412981ae0b7c27380491db63c6409448eb8fb21a3a474cbcd04a10a361ae828c91cb2e2449448e18486017a259c4e70965237676a895c91b315fc06448d59e522fd227fc99d13260d144cc431f829213fc838801d04620c7c04744ff890606840cf84ff1b5223460a483051c32101c09e8068919f0a5c0a5850e919b073c16a907f1da52326764823102960c22462c2070ea123064be8fad0a5a00744c348bd835a06a47738452917731dc3a18ac4897f2124572885113f20aec25f40e78e6a039a028c05700a1167e646896e83f317942294005800a07e2026c04d0b3d13ee02684fa916b01346df4173800a01340b940e1809a03822a4c005009a1522455c04d000a23aa3a0c04d000a1d0244bc04d000a2742006c04d001909960268264873f0134002839e80bb0014026805c90f30014026887890ef0014026890e8787001402683c290e300140268e3490b301347ba43e5800a01341f24267809a099a416c04d10591cbe002804d0e5d1a1e0028686906700147cf4825800a0134616481f800a3922409c04d000a42aa3fec04d000a2cca3e7c005009a28721a1c04d000a0d0a3c5c0051c8d1dfe0268be28ee701347934597800a01342cb405f809a017a3a7c04d000a318223ec00508f911ee026800508f51d2e0028e3a89370014026849a8cf3013400286788e8f001444b4745809a00147094743809a245a394c0051abd1c9e0028d308e4701340028d468e4301340028d108e3f00140268d5a8e3b00140268cfc8e33001439146d9800a1c7235fc0050e411abe00287188d1f001402689b08be30014026874e8bcb0134002874a8bc7001402687288b8b0014026874480eb001402680748b830134393454f809a1d1a02bc04d00ad14d602687428983013438f4453809a2cd21f8c04d13f50dfe02689b486df20bc64e407b809a00143608ae90a822c0437c82cf0a8e1ca43ef836f13ce36e403d87f50742243a1b7c04d000a15c42a086c10b660ef41c583ff0aee13c431287c710ca0dba1a7c5c31b05095612a898e868f1a3c33a829884ab26542b8899512c6250435f8952847b0c8c70d86e6840f40244b1420596b226620adc60307e104ee09d8b22824f03248378126823313841e6885920de134a07bc04d000a1eac14d89bb11ee0d1c6898e5f069e112c67e8075014a1e4c11e4099819215fc0eb407192ba1f3c4ac404f92fe1fbc4b9403985e20be40ad8d8680671b042a7400988e22eb2002c005001200e2002c00513be2372004c03311c23cd42368008807300cc4708a57119a001446e8ae50d6614d201bc39b09c2114a01ac5f1079a138407b403384ae2394002803f11b900160278099000a2344019807111b217645e088c08067013c04c8037007200d42b7857111b218ac01985c10c9617cc3b7868b0d721adc10b825481171c1c3828c4505d500d60278d6b104a026400288d1006a2a0c4624035800a234402785c5006e00d415b8118806720942e2878b000a234402780990b5e00dc0198035119e230410281c50116231408cc2c3058a0a6c054833d006223a2045cafb05ae299c045404f809e22f4470800511a204644748099006e00e451c88d90d5a081c4ec88c4840f16bc15b82070baa176c46080490db1) (q (ReplayFast.packedGroup 6 0x6bc6d080a904ee252c33885710ace2fa4406880b10120c6c5d98a69147a3d347a7883b03f10b76233847b096e111402585f909ca085424082dd0d4912de12b803f12a911ee61e844488cf17fc43184459292001c213c25712a9105e0038f4512910ee6356899a81370edc04d43b386b60d6400b86630c5a280422b861b05f61b921d5c2df195a320c27080dd1d6225f211eca89003a30bc1918b5f0dce1b8411e8feb05be425a1b6c6cf0da63b2c125841f11690aee361880310c21732001c1e906720afa000c7770fb213040008003112a227409a85d283032154399884913860cec0c08374850315ec4218655050104ce4248a3d067a2a4c575885113f2176c6b382351b2e04cc2f8869d053e1d9415d84b901dd08d62ed81e1046a1aaa1afc3eb12d10ac646c82b081ab0c7c06a8a33105e01a477180ca85cb123457842e190a61cd44248a3d15e50aa642489c3147a212c02c81db01ed0a962eb859b04823ee2144c4d91afd0a162a385450bc909ee35f87da84bb15042b88a1315ca1f1423d8ff91e9a2c3427883bd11d509462c180c91185053604f82c081ff150451e87c515161b5427a87770269001e003871308ce2a7407f870904a206844ee40ff800e1c4c54e814d15de195c389825d01fe1992128c71318961c242ff866510fe11a412c42218e2606e66258a0305d6150a0c3c4170f2d055e1ab870104fd05360a68a2b02ad056666982ea82af0534359814d000e007401886c302ae3a9c367830d0c4206e45aa82211136199c69d415790ca1cd410183650aca118c0038861029a007401884710fda125c1cd8ae71b720eec2f6835f1e050536003871305ae05342498ed70d7217e4144414d89d63d0c00340bf8e2620fc05f4007800e1b3424983b30112053401882d70a62082c37c86f5059e151c32581571016159c69e836d0be23a9c3ad815282af14c42388a690f920ee45c984f10ade2f120a9c47110c2216c43287ed0f8a1cd424c84f51712317c05080c2829b124c0a640b78142056409a40078112124c0a980f3006214c46f6800702a6022424980f3006214c423886cd076602a405b886110b6219451e87c50e6a1bd437c82cf20aa13c427a83ed088a061c2b8868f0ea61ddc055813500a6055c3b58568816f2b8405b41d185c601aa05bc49302a603cc01880891d4e0c3436683b3000e14c410586f9065e1c94182823101b62202003c1d1000e054c2ff8089092603cc01885310d9a0ecc78280b7041622e437a86f90c960cbc6a1862b0afa0f044e78cdd04660a62105c86f10da21cc3f687351436039e2b381af001902de24985ff011203cc018853110fa02dc43980e713d102de45c86f9065e350c3b7878907560a9405b830483a327040038153092603cc0188089167607444a78531041612da0e8c00702a62cec044849301e600c429886cd03a2254448a825083a3001c0a98b3b0112124c07980310a6211c42b881d1044e0946054820b962e21b453487a483a3001c0a98b3b0112124c07980310a621b341d9891f15fe06bc1428be882a7124c0a940078926001c0a6c15301e5001e04480312036001c30286cd09260ecc0a98a4305c2137c238849303a2053458b886f10da2b9c1dc857104f50536238888d129e252c3bf807a800f0224366849307660b940a680310a62082c48f81af05c2001c5f4414d829a03ca105cb1710da29a4753816d861a082a089c16d03690186213825102a609444b9842701e6018423885ff0766158c4c8899f055220144bf8877022601dc55e80dd065e29fc535480589be17fc56b8a851009044e439873510de09444b980e70ace13ac089892e90ef1fd45738a4510de2dac24c83a110ed039e43780e710e523261d18b6a912f21b43e4886f0fda12640ac84f48dab151c167868e84a31b5444b84db084e2cbc12846d5965e225c36a476b8ed62322474c5e30fcd23262f28e6c912f17fc431c2e31659201621388e909b603cc57e45638ac617e45de82d70ac617e426f8f0511d1158e0a68863100a25fc531889709ca03cc4b98563101a1fb46b14897942e218e78286d5884e281a2e5ccf11da5109e2ff87131f522a7457786570e0e24bc4bf865f0342218c332895508d21b5412c43cb803a160433385cb0b920f2c1e3842710d709f40f94863803a2a3401840e190121fac070463f803a0d641198c490c361094293448b8afe122c352438d8afe0e342d246278c7e218a101c2030c4e1c4c674422184420d5c55f8b6514fd080e01f8203187a03ca101c86b0152080c338801d0112225c01f904b1f61080e10180fb01e6120c1eb486b848a0c7c2958e81105e019c77188c88c4f14ac2ff8aef19d2189c47680a88c4f14ac57780890bfe1b341748d2b0c4e192c6ca8b568c4f189c62788968c4f14ac5778671062602242ff86271f6221ac81d828b0f3e23cc345462785d216042f3862703b223bc02c836b0f3e23ce3108b7e912f225c49c48ed9446091244bc5370a5a022400e80308e131c24382835b0cc623b2427c84b1092121c4e18824909b33fc6778966879f0f3c63448238d4612b21fdc60308d60fea0b2c12502ca02e2096c04905be275c09647e58a9e1e6a397c5310a5633ac4b589271a4e253235bc3191caa21721c5c0310d52261a144c7e51a9d00c62ff838b130a095c4c480610e26) (ReplayFast.packedGroup 6 0x1ccc0d7898b012a0c34191837512ba0cbc198894d01df0d1c2958eb2812b31544c540558062261c331898b00aa03bc0ed88a3131202544ae8711047905f616a8357116e2afc56482cc812b00c44c3866312d6015407781db0d52212c40a87ab1092270c42a873302fa25344c58157130a3ee40e28819017629143ce898b02ae26142b882d50cc625ac018898703b61aa442889f9109634143fd8977012a2e8a0bec29b0662060c1ba837305e60bc40db81ad014a08e40be41db81de015401889870cc6262c2eb85dd130a24ec32e8157006a21744c48711147629cc11e87850cbe0d82077c66312d600c44c380ef0bae17742c58985127600d4528897681df262c0c58031130e198c4b586a910962b04077418b8c42104c311898906562d7a077c98b0cc625ac02a8031130e1aa44258a6910a61cd442a87330316171c100847308de11d434f884913861eac088889d03b60dd42cd81a9117a14d4179876512ba03bc160894d06ae0faa0edc8491386044444e832f07d625340c0833112ba0e1429a87650d7e03bc16181e703b6261401a893a84033b2c0d68c5f13120dd4295832f1d65062e3318031130e25ac35488550e66214c39a884915ca21444fc884b148a01544c5889d0ff6062c4a6829b1d420a744ae82cb06720e1410081ad18be30c42b683a10db21d1a1c2c6210c4a26241918b5e85970dd42cd81ad040321c4618418b8062261c67c889d02ae0b544c2818b12ee043c1f581d9065e0a341a2837506e6166c21b81a9035a09ac0fc418b82ae2614018898719f22274510818b04020cbc16682cb01ba076469c85f3068908061b9859b1cd2114c2f2820104d60d120c5c1a903160dd20f5c4b70a560d1a04ac46d0b8e043c07e81d903d63e2c4d384d680ab198c4b58031130e1ab44258a45024e262418681111316025424a8055082633e41d18475093e030c3ad87b3063a25ac01889870d5a212c522849f0176171c2368815070a41bc4438fdb1aa2071449d8d8313090256429873510962914186896b0622058462f895d09320574295846d1d1e138404a84cf0792005a24ac66312d600c44c386ad1092270c4258127061a04444c5889d04120e84256805f0a6a114c3ad87d309a6125406187eb013e20cc0c18571129a055c4c244d392d600c44c386ad10a227e44258a450b0e227424c8b6302ba11b43938385019241bc7ed8d511276261479481dc870b13842368031130e1ab442489c3070a0f144a684d301ba060a256c663024e26244c5830f07662572104ca45102a125c24f869b08ea030c3ae85c1048e092c2ca4127822200c44c3896b113a1ab418c831b1096291453486cf0c4614d43ad8127092e2f0c24f4127822200c44c386ad109629a4367820912760b7c18c889d0636188c02b87e70a6a1d6c22988530e6a29141cd83a10b5a012430181a5095a002c06189cd09c2049c1e283f6895b29a436786230e4e395c43c8bac84130c6444e831b0c46015c3f385350e7600c44c386ad10a61cd44288a7b0bba01140e384ac808b16b402283710411198e01889870b0e121433186bd1276381442588150dc2035c373830d0cca0acc4c281c503ae360c2d48b4a8dcf00c44c3866313121af449d85dd14dd1b8601889870cc6262435e893b0bba249c5378663131200c44c386bd1276227418d8665130a381442a8733035e1adc4298735199e1f2c21ec56d00ae10f455446bd8cc626240188987113a19944c285d70716212c4298a690e6a1b3c3698e2d0c460c3418d80570fce19c449386b9835e16b2338c0d71fb5199624289de8cc73e344c5465181ae18ce16a88c28c0b01f41598d4901710ece32b871107661c1a2ffc3090c3604fc637459d8b0a185422b84550b3a0c220f7cf99124d063e5b4870105d608cc31f8c491481058e7088f5d04660baa0acc031130e2a3c4bb415783de055c0c7815902c507be0f782d5124e06bc0c7852b172e12aa0f7c1ef02ae00c44c3818f02b225dc29582cd01ba2e1c4b584850d4a2e6c5d2415782ae063e51d8031130e29342ff895d14d229f44c4418b8316063c69c44eb89d6218220bc4850c66105a2ffc6671eb90b76242863305b917b62f186508ba708cc2be89ce83630a6c1898c5319c20bc40ec81b08b9b00c44c38e1d16dd0dfe852845881c70a1c06fc1a108be005a049cd1301c6037c1bf406d846608c404980170806102c03645698062261c2ed85dd130a23d44c145638c4613022a1c3c908c113ae54c84aa870b11b43a685c6825b15c451287408253139c09681288563074c1588384897303a43a141b7836e0a7415f43478e22277401889870e2212dc146870308a235645448b99124e0b5437086890c060d1a25bceb314020a32256c89d0492114c01889870b1a1ab44258a450e4e125a255c0311a0111ee0188987149e00c44c386ad10962914255898b08f62e4c4c1841f182a125a255c031130e1ab44258a450dd612ac34b846d0d9e188c3c4842689571bac67c89c1084d11ee311898b00621fdc4c34467973214ac60c4445933200744c24427930600744c942c98592275220bc485095612b41d880cf00d10b7624288f884ef15f46d940338066255c13b841712a909de0198957113e1112019c42705ba111425b8951129e00cc23d89330bb2119c48f888d09ca17fc35e81fd0c82))) (q (ReplayFast.packedGroup 6 0x2644bb8001129a3d7429585651ffa34646e58e2d074d000601889870d5a214c39a87491092270c42889f900d6261401786c10d3222740018075106e194c02e893b013e1a8c0008983026718ac55140018bca1f843478031130e1ab4429873510961f245348a45092600bc36286971c5a33e42d681ad0001027e03589850062261c44e87890d4a260c2c285d7013a22ea04cc031130e1ab442489c3005e1b3470f88db0d32155c7ae8f6d129a0cbc160848d01ba06aa035c9df091a01ac01786cd1c3e199c46d8baf002e16042f740958bbe2782035c031130e00bc3668e1f0d5a212457286670b02236c34b89f506b6306429587c10776334202ac565097610ec2a4402f8062261c52b806b124e06bc018898700aa227451e8095067e00bc4c486ad1096214c42a8a690e6a1ccc35b80990acd00be02a8a3d012a0cbc035809f12ba2a1c0ae86f50c960534017832f013e257454388dd064601542e7806b02660b44169827d03ea056406d8a6513e505665438ea9212e15ec0368e3e829b0254197809f12ba2a1c46e832300aa173c035813305a605340ac8ea8829b0c8c06d8e09194e05320aeca3d012a0cbc04f895d150e237419180550b9e01ac375852b19d204cc169815d029a3aa20aecce902b3270484b414d81b6382424289ae82670abc16680db032e382204ac05516a201ac493809f0df21bdc5498133012a2622099c1af0062261c02a889d0d5a29b458a885310aa0c6439a873306f209ac04cc81316ea2e4a04ac1af0062261c36686ad10a6215439a873306f20dd445582430f621f8418e8053215901ae04f895d00aa1bac0188987022201ac4a685cf012a0c8c04c84850c9219c45e78983212e24ec70288dd0fa2023c4248223103a28f44888b5115d604cc674898509ba0f4c26840998062261c02a896b0d5a212442a8a3d13861ccc5a88aed0dee2a4c04c8bad01ef03dc3ab81270186058479741278146053207bc7610bca375413882c481331a7c04c409b975a1e7404cc4750e390256018898700d601542e7889d1312056404a896b0d5a1fdc58a847b213a049c369831911690256018898700aa01ac2e78159129a044404f895d090a3e646c6842f1d9219c449d85690716173429e813313be2612035c031130e02544c482d5013e25740358ef30826161c07b893b00aa22747a887f70d5a25dc425885507d629a4399832f1d960a3c45a409585aa027c4ae806b1de6019c018898701ee0c8c323809b012a0abc568896b013202ec3138bad0bbe2e8c2e3406b81ee0b5404f895d00aa1bac0ae83230fe601aa0aec0f7127600c44c389831c0a212c53482d5024e035c46140f78062261c0be81d3130603dc356884b14d204a4093c127131103de0be81d313060b5404f895d06460abc3f980bb01ee212c52282e502b903de01880f7130d05f616a84eb02fa0ab2093c1270da505f604f895d061a0c8c369898881ef1aa45a985d50eaa261205ac32b116e0f7204fc031130e027c4c48055066e0ba4375889d016a25ac356884b1092214c42a82e1148a1eac51e89c30e6a1ccc6198cc5157a192c67480f702fa249c005894d05aa043c0c581ad034e0194033841311de076c1b9830d055e236478041db866e1d2c1b88777098208e46cc41a785aa0cac45b884683170dd41bc856d061a0c3c18888ab055e114c05d841b093d05f63258337035e0de42b6828b08c618f40abc5f50d1903de018898700aa02d43568849147a331461988550e66214c39a82e1109625ac19b889d130603dc0d78b5d06f20c3c188826b1156114c3ca83a316ea0a442ee881a81ef260c02a86eb0062261c3568849147a3314674852b066e2af461989c305c2212c493800b129a03f407b82d502ae2614461848d14e203220abc2d50dd633a42d78ba281ef043c0ec80fd0062261c55b848d130a2b6451c400b95260a6c07b800b0e3902d604f89890062261c02a83370dd6124c356884905c228f46628abd19d202d44c18157124e1cbc3ff82a91275055e3758031130e212451e8cc519d214ac61988550e660cdc44e81af16ba0de418783111156114c3e58da4816b0ca4144409f8062222c4c34055816a2624255884b14d229f44c580550062261c4ae8357013e119c493409f80aa262c05a89890956212c5348b9502f9015602a848502ae1a9202ac157129a02d44c48031130e01544c1889d12d61ab44258849148a29a44e18ae51d961b4c367830d0632062c05d82af0566074c17381111822125c20f84530a6a1d6c06180a3013a027c24587450d6a25da0c5c031130e30445d6415780aa15f44c140ef8af6236483f82d50b9502d602a89830afa01544c1818b12ba069c1958413061a262c44e80b5124e06bc255885502ae1ccc4a68375065e03ba05ac98b00aa260c0c5895d034e076c1958413061a00c44c3889d016a2534356815785360cc4425884910aa1eac4e1873303060bc4179837506e608e405288bc816b055c16a86a5016a03242e541db8656191c2bf83af0b5616940e9893b0baa00c44c386ab1092270c0f585df134625320d3cc231315062e02a8983034e262a04ac3230566034c46c8a750ce616aa02ac0950062261c02a89270d5a215439988530e6a212c53481af131622744c48ecb0d6e1b3c0c580570fce16b204ac031130e015449386ad10aa) (q (ReplayFast.packedGroup 6 0x230c1da8ed2823702140548033053636f4689891d2041043627285f9042902b62c08233003e0a541e84085821a08840424097873e1a3a042c085030a018400382450b8e080c056803312d22e3c49182e3012e03246e6901b1185025e04282450b8e00040c2806104061b0c04b830d0da6216c3e284f107fa0c84086858518de046a04bc085030a018400382450b8e080c056803312d22e3c49182e3021a00043618845055e0ab406485850d4a0e4c1cb811f10b61f1427a812f06120c14118816d012e01a421686170c6a11840c68701189d047e086818500c20214122800118fe188408d410d830a01840038085112a091400086c3015a00cc1748089140a3bc4575886f10da2b9c53487c90da60c3418c831b021a171c4b484f509e20fa4097841912460c145c8845305c60da43ba87d7055e05ec064813506fa03a41ff8441098504360c28061000e021412280010d8602b40198089140a2bac4368a690da60c344398735138204342718f2c821b021412281d1023d02fe1c08186812f19b40b64085890a025c042864b02fa02fc59386a5027e052c0a28611141a0c0c086830d011233a40c5851d17f601820c5cf390a4d043659380bf015e34ca05fc08502fa2f5204bc08502fa120405f8097027e2f5204bc48109b6025a05fc481010a05f405f8069034e2f5459380ae817f05f411880bf03b62f8205fc17d193e0c94118806703de149a04bc3a911c502160c58231010a139420b408582fa07ac182830d090a2c9c0c58201000208cc118817718ba01a403086c3010a025c09580b9034e03745eb8a2f04061c3404480bf0da502160be818b046207ac182817700d22c9c056808500fa121408680b883d7062c2428b27046204fc057806903d610bc52941eb93e62c9c05781ea840308cc118831f1d023c6c00b845715c6233a0c5c17d031607be593814b0615062e0be818b03b72c9c057830a8317076c0c581e38866109430d418b82fa076c624818a83b71214699418b890a1a940be80691e8e149c0f5417d815a062c1808199164e052c05789f3027e063c0f581db02fa26fc28e822303c5076e0c58301164e02bc4f980ad0332063c0f5813f0296076c29384030862186a0f5c4e51045076e056818b06022c9c242814b015e04fc0cc818f13e60bf40ed861b08623c5c03441db882228fc21284b082db0d6c1ac8096821b12140d3810d09d21f740b641a789b61e8a0c5c485164e02b4352878900fa02e40ce818b031e069c11882fb1101069e184861b08623b220c7ca0d1d2d062e30a83091d92109421184b082fb1c3c371416d890a13a45e44159964e4052056cb2f01590536764873c82470bf405c40bf90c2219457387351d760d92056c14d166e048c05f82d70dba3b4c65f891b015905360c2803f807e0182091c18500c202fc16b803f17de3b4c26383d681f71614305813f061102fe0c280fb00c2001c122812312da225400086c305b602fc4b78089140a05647a786d31c5a0c6c260815d10e61cd40a6856682bb151436a415990c2216c4328ae7147a1cd437c8567065e06bc166892301ba3aec1af412380c2001c12280010d860b6c353816d0da62184573815900620d5c3db82cd024625a20acc061000e09145028061000e05b412280010d860b6c5f4814d835e28dc491409583520d041ba408d8152258a035c95b00b900c6044899c805f425c7084001806200044c4802f0e221fc2018c08d0062261c035896b000226240178697113a262c42683231d521ab4425885310aa2eb452287350e66125c1cd814d0b9e02547ed81d3124e260c0d780c1173233e42b6837506f214ec1218098812b262c2e7894d00022624017862d109a1a6401889871276365c4c2801f0f6a025484b414d805e1a5c018898700d625ac0008989109a262c0468323055e1ab44258a45092e215439988530e6a2eb467f889d05aa249c0d780c1173215b4378841b1bca23841ba409f8d2e3baa046c0bb0062261c035896b186a00ba035c12b000226240358c5d046e147419583291306147c242802f0d2e1a540188987113a02344268ea916623c3c11889bf038a073c0cc814f08b224ec41785811c0a177478e89851096214442488530822205453d89f915ca1cd42ce8a0f0abe25dc6748054811b00047c6898880d704ac2428001131212c446980010c5a262202ec4b1011a0edc2d18fc2800300bc3668e1f0cae01ac4c2802f11b61b3470f86990d2e00c44c3800102f627d41ad897718321ab42958ca71092214c5cc8ec913862b9439a8927082612ec2b280f9077e2534232800311d1000601788db0d9a387c0188987000225ac02e890706b21c34295855d1732063c0f7405d964e01f424286a50f120174295802f0062261c5cc892700d626144c185d70716214c39a848511b61b342b381a509ce3b6c39f82530b52075c400409989823bfa02ec4370062261c0358985005e236c3c489830bae0e2c42489c30d9a387c3608699113a3d747b6894d065e0b0441c80dd12ee135c05c845505fa0c042ff400180ba000400b405d8062261c35688530e6a212c5348a45005e1a5c5d688db0d9a387c44e823306b2174c4e7870d130616142958e2d19f2027462f8b990dfa14d2000c02f0d2e00c44c386ad1096291424b88530e6a21245728a69175a1b3470f88db086e) (ReplayFast.packedGroup 6 0x1a8c05c80070176004400086c3018e266c2c2807d00122a82063c0111c3e031c38640e980021b0c4568699057e0b040f381e901d612e401440c7800e004400c8617027618641198e1f06b6005c201840b06fe00043618f5d12aa266c22a8437065e01b41fe8097132222b434c86970d2a033c4bf80e3109621244e182bf058227b40ec80dd01d624bc44980c7132e02e4001882503ce12e4242838907422a82071c00700021b0c1dc40cf8d32123426b80dd1371025e4e0800700220004361897f012e0e6c4cd8789090a29445504097800e004400c857d0c2e04ec30c82331c3e033c1ad801708aa0cbc00086c3012e3d744aa899b0d3216947cd89971b2e17f44a140cf8022387c38680978022387c09d80190afa186411982eb0c2e115c2ae835b147e01b418283210bea0e3a00cc62b000e18bc637801100021b0c4c8899b0276387c00c82b706ae3d74383867d019e265c06f810d134203cc5a982d910920b3457280dd012d037e7648abf1c22058c0b38233055e07d416a88fc819f004470f813b1eba0adc2c08ba71946301c7648ca68033001c00880010d86266c70f89550032160406789431d3617ac0f68b1d0776295c0ec801100021b0c70f869913862b9415f8029065e25fc7c58c78819f004470f81fb0bd20f2a00cc01100021b0c4aa8991132e0064003801100021b0c4cd85d71c3a1aac19c833b10922b940678a39068a112439540cf802204ec70f832f00021b0c0ec82bd01c6025e758897e8033001c00880010d86266c4cb85d712aa31bc0aa8621115a04ec70f86990d2a006435580d510962144424885503d2079c40a89f913862b9439985910b1e0b0412080dd01be0d641ad8017086e033c4bf80eb01d2025a067c155115a12347c2809d027e02e443880cf12e5037e008813b1c3e037c071c1b90e1a1a0c64582ea81bf0004361897f1536346445686970d2a25fc51083f081ab1a644e34019800e004400086c312aa266c34c81d9138d004600e8377002200640a5409f8b0a3b8c7a54019803a0ddc0088143022a31bc28340118032007404f80d50d8200c4247840f0a1e04244c988350dae14ac2c283770d2e1a541858305046620ac008825b0732185c4c083bb0c9619543fc89988033007404f80d50d8200c4247840f0a1e04244c988350dae16141bb869701c6068430f88cb046625d400c8b411861027e00e8377013e037c182830904620a5c4f88121023e046a090c297034206742888caf0171047e00e837701be0c24118829713e23c6c1828b910d2e1b04018810912ea264c41a86a91862212c42983a3148a29a439a84991c5a02ec05c819d002e10dc2068fff1b95037e003809f003a0ddc7648407119e004421589e50e2e16045a6409f803a0ddc04f84070c260fba04fc491000e00741bb80df0c961a5c295845f052e233c78d80e306160c14119830d04b614a451780b90176027c3608bad12e9037e1188e1906120a1c12f861d0d46037c28840d5881e123c06a850e822b00741bb81430a0a052c2c281148237035400e83770296001c06a869713360a5c08d840d14f214444bf852b173224bc08f80b901ba2e0a08fc0cb013d046e00e8377002e08cc5c881e31d91035600e83770b0a103c08d8007023e25fc247840f0b0a00741bb899b0dae14ac06a831f034225cc182882b07320eec23c40d58dae03542ae411f881e161400e8377023e1b5c2a8825b04661ee4661861f0022063c183411f881e161400e83770237050c08ac14906dd035600e80d4813f001c4b9809f133503560038e1f052e0ddc34b8695133622b404384370cb21914206813d022a03544c8851112fe34b44a1852b0d52212c4248853148a2b9439a84bd0aca037408d840920b6232c0aa862112e62d8458d81cb0131046e2c280b901762d8c03e897281ab001c4cd83771c3e021c09e8297081a1444228852b12fe19144c881150d2e047c4aa815b0b0a16044cb812116a6212457284bd16e6037449780b901aa2c9408d415b9c3e04544f28e1f022a10240bb811f010e0a5c206851106ee2a545a3411f800e1a541bb8e1f023e20bc08680170f4e045409e897f133619844cb86451322175c34b8fb502422d4c1dd884b109211a440a8ae5196212f406e815b20b6232c310871b0235056e0038e1f052e21042c280b90e2e05d46378688827b0a5c12d8a7904c216140a54121800e266c4bf8fb50bc212ea08fc0071336020c1aa831f029208344b983051c3214ac0cf825b052e234409e897f1b5201a4217842b08f2046e003829710820eec1ca815b07ea02e409084ec821b08cc1a9901c81e7001c4cd892f003a2a6c5cc40a9892e126406088708113001c3388bce810b36342178671043e1ffc7648f0880c3001c4968f3f1335012e24080b9029605142b0872c807f1ab40184033803a0002003c03f15c200cc079800704ae0612003c2d700662b8412b806102fa001c04280a914fa219439a8923035e080c2b3403395c200fc61e804b0066043404482d7023d022601f8ae1187a00cc12b80611e8a080c04280a90d8a046a019c4e5010a02a4240816d00660a6c12b8f4500c202241bb860f1b1e29720b6c187187a05b20c3c4e50bf2364a08dc089010a183c5db811a830b0184003808501524064524403f84ae00fa0bec4df17d905b64ef8d4e823f))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c32b80ab0e0e1c14175827909c22ac40b283e107ce1a42055c65718de1a8c2c280df0c121a0405585570a85037e080813916f502ae003860b0b0a1a8c2b7806f0c6231bc310810900da004432b801d0002005c055899b12ca26444cb85d701be2554198829b0d56212c42488150f561fec4e1859108e2060c0e2897301ba1812055c0170c161614351806f0c6231bc03686570156037e1ae9015203a075c06682b302d202e2055c007003a00043108c7f10ce1ccc2c286a30156258c4a987af163e03340978811125902ae00e80010c42018a037c621003a0004055806300dd02b62c080ac80df037c0dc867d0cae31bc03789f5015605543178621021201b400e899112aa03ec08d80ad132d046e4568011003a00042b885d70d56212c4248855102a270c39985911e3e3b2405f870d065e06dc1208115053e21c461d8972822b1fec24389eb08fe1abc3c040fb98de18bc76480fa81bf02ac63786210212004400e800101be16142c0860b01f604fc185832f06ae1cdc03184370d5a22b44bf8955132e135442740df815631bc0aa8621021201b4008801d0002045406f8063115a26444bf8a9b12aa265c4fe84770ae2175c5a984bf1f7226ac424885310aa0ef40dd829f15ca1cd439986af1d623ff415c82a508a5037e08a80ab0c42007400080630212188405586571eba154c08d8c0b0d0219f43178c6f00da26444cb89fd0736037c1fa804901e5046e1ab8011107a116c16882cd002e07d416c8ca71ce203ca08ac0ab0c42042432b801d00022ebc08a85c90776046c39b870d0a562964649806312fd046e32b85ee822b195c2f5867d18161c1438381a10b4102ae0038c6f0c5e1884084806d003a00044cd898f18fe21845738115015615bc2b88995023617a4003865711822e744be411b800e01b44c7865718de18bc00e8115015615c44ca856f13ea06e433e80ad815a2c3c00b411588da3b2407d86a48157001c084899b003a00043108c7f10b61f143178c6f0022195c05581b90d023b2405f870d0e6e04543068542822b0c2409784f907fa03ec30f40bf85d61c04644406f9eba058c03782ea8157001c084899b0c42004400e800118fe216c3e2862f118213d409780ab1d922afa055c0070212266c0368621002200745bb800118fe216c3e288c109ea02ac09780c712fa219439a886115ce170c4c782e918de055431789530e1624b40698ec9060a03ec1ad80bf1e42265205fc00712fa254c385892d118202fc2ec89411c620eaa05fc0bf0b1d042631687110766195c6ac86e515120cac38384251c1503ae1fe84f6810b02147cc40cb81321592058c011132e25542aa8990815f16ec329408b8ae615d41f2406d81d601b408883b30022195c31580cb011615f430b83fd003a0004352846d090a1ab44258a450f9213c454d8cf514360032036c62b0afa2b1c32b857d0c56185c07583b3015e01b4119801d0a420424386835b05f6005c0d987890816100c058810d82f20dfa084c0eb07660074375808b102e0044065857d0cae18ac30b83fd000214ac22b84f1147e200c58889e081d715f432b862b0c2e02bc00e85f50b4e0d9c4f040e394fa33da045c57d0cae18ac04540718022007400086a91096291453487c900e213c42388a7d12e5032e32b80cb0c5615f4045c08b0c2e038c0ab857d015e09d412681330531038e00e8421089a1a1407140cb8afa195c3158617003a032c210844d082217d41c640cb800e22a42be86570c56185c1fe8587003a032c008899b018e200c3e38ac70fda21944b880e986da3e82071c38d0821032e057862b0cae1c442fb40c7800e0074000897d08ee230400884f0815f18ac1c1406180c2258a04bcb390d19006600e8001002237ec4b940118022387c32b8018809f1a8c2c2814517a9006600c804f0b0a185c1cb86a4809f001c05780c70a56004400086c3012e264400c899b0276387c34b8e9505d625fc07180d10c2e265c35185d716a6212457284bd009e03744aa80b906ae2afc15382cc809f001c00086c312fe266c34b84bd16e6037449780b90176032c02740e38022387c09d8019018e02bc07580010d863a54175897f0a56025c4c888ad0d2e185422b8a3f08221574517842d06b6038c4248ae500520eec084899701d20ef44aa8b73125e1f3c4a180490c060fd2084c0071336000401483bb1d2a1724449810912aa0b3428182d51286333c4974109856e16f2071c01101c503ae74a830b0c360d6c5bc40af800e031c295801100021b0c04b89910032266c09d8e1f0d2e04bc0678581132e175c05782eb0466186c1fe86a91f2613ca057c00700220004361899b012e264409d8019019e16044cb8585018e25fc057852b0d2e178425e40cf8c3201b430b40af818e066c2ae8007015e004409d80dd00021b0c4bf80c70a56025c4c880191336387c043845708a2034430d899706020bfc5a980e9019e2552074c2cd05a207d428182110d19033e00086c310922b9401483bd115a1a5c5b987cf125e3f6c4a140c7800e004400086c3012e264400c899b0276387c7ae8955018e16043868997065e0d641ad85d7002e1aac42489c315ca03ac180861b08aa033c074897e81d7001c00880010d86387c09d8f5d12aa031c386832f13361a6404b89910b02265c2eb86ab1092270c16080dd0b0a) (ReplayFast.packedGroup 6 0x1840408091003a000405586ad109620545348c7d0bae2b7c2b888550e6621244e181fb0022195c4b2895520260a6c15f87fb0006079c238847d12e61e6405980df14c6166c5a240bf80da042400f8081003a000405586ad109620545348c7d0bae2b7c429873518fe3cac312862314fa0c6c26087e3017e256435c800c817f01b4084801f0102007400080ab0d5a212c40a8a6918fa175c56f8c7f0c463cac18d862509821f8c53e88530e6a02cc35c8920816704a403040ab88022642048c01d000202ac048840105a629340088a6918fa29f42b8855912b1024600888ad12ca26444cb89730bae15c42388c310d5226ac1d083a310a60a8c15082e50e6a1abc53187e10b590206003801d021201b44c78061003e000404080908157120400e82d3164e405403e80b9059a0abc0cc8f908123001c4cd896314fa219c3998011012204a426c892d05ba2c7c2d48f0712a60b4c09582ae8123001c4b18a7d10ca1cd443087ed10b626542b888a912e211c446282e5125a2ab467c84971d3e06bc5c483a1018202f42d6856d0a5e1f8404c85e50d5e08ac15081c903ca070a040c0610212195c00e89f502061234040852b0e1a3d7439b83c9180a11a408380ab09ae148423081b31fd202cc20180691d9205e2040c0070cae0424008806d00de266c00e81b900e23d744a9801f0e1a1cdc2468995131e22a40308001017e1b4c3678e2d061a0c6c31185350eb6034424989f3164e01f433880810b3a0274496880d0c3603140d7876d0602024408b40d1800e22a429a84370ae225c423880990aca1a1c40640bf800e219439a8b89125a02ae1e484e1099d020600386711d8d01c600e800105d602fc1198e95061a186c09786d307fa0e7427b4061800e007c037810900da004432b801d00020184038870d0a56020411983030c360c341fe8e95025e13dc40187c7153221947d186d31335020600380710cae01b4084801f00c21c34295808107d6004404b899b12c6034c496409780223ca45cc892f03aa2482040c00704c6004480380811e5207547d188d51122257c4b08935128e214c31281e10e6a28e41a284490a9102060038963128237244574071800e0184043806f0cae1234084801d06b231141ae82791fce16142088fcd084219d4346870120f241bc7f4909a80c3001c00f810900da004432b82eb0e1a01841e48737002e0a340ce8193200e01c42ea83e307ce41e42368481100e425c04081250176025c0038254812f07545d689588103001c1738d7080e3195c175870d00c20f2400b819d00de00740388cd500ce108445f40718cae1c3439b806f0c2e186c70586a3049a2c8434640618cae0bac386807100c21cdc24684d701021614059809708d2118204bc08100de195c22686150d1a2dc4482408180de195c30b86390155018632b82eb0e1a01bc084806d00c20d845b38c270102338c40386a3212e025c30b40618cae1c3400f810900da0074000848d00c2135a055c44d1209018619780dd01fa0b1c0308f29002203440558a6f12c903467d1884b14d20bdc4298a9f061a0abc0d79036815b02642b640718cae0bac382801f00de042434280708157004435481d510aa298c3e1409785d61c3400e836116ce309c0408ab1082213840328fcd094901c62ea82eb0e1a0cbc008801d091a41e4267808101ba138426c81b3002e1484230840b202a02cc7f48361012e01c44cb8943046a2552038c40b080601c45374097800e102c2018011133624b40d786bb00e30c342ce810c803f01bc32b801d00e2007c04b89f505d60f540568f5d0b7a224a04bc00700de01c400f865701a2160400e85ef10d217a46688293078e1cdc51f8cd50e1a19fc2108097107a0654109821113e60fec27680c9190501c603780d107fa195c2c086190212007400088c711de09f40338cd5163a17542f581f3015602c4354884b14d227cc03880e3153502c6003899b12c6031c1ce8a7c81570bac2468bd90e1901be00e863100de02ac13f867d052a179c4778a08815701bc3108109003a000405580b101f6045408dca9b1219045603180fb800e00444cd8963125a2304069c313123102c6003801d000201b4084862100de02ac05882b718de004408880d31152266c4c78963132a25f44608c7f062615c423b8f6517d2218442d87530fd61fd40d482a3192633cc076c0ed077a1c643b340d38162018c0aa801112ca26444bf8a9b132e2d4c4fe84770bae15c442488531f7226ac5728735038a0a8c7588d191ffa037424d82d501a6250c641816f056902c607d806312ca25fc23b80b081f7001c008899b131e26544be82070ae211dc5bb40ab891a02ac35240df800e007400080df065e1c342958e3320263d945cc87bd12c62c7c4a940df80c20044356884b1092214c42a8a6913862a7c3998c7f004225944c8899712aa26dc15285d70ae2079c14d81151f7102ae6378585019a195c0558707065e1c1429589d9021231bc03786a30b0a037c317862100da004400e800101f641bc26580b30366018408d8521149205e4238830d10ba02c44b2411b91ce0e6c08d8b991255046e4fe844280c3001c03040fb8156276432b8707065e1c1429585850d4615bc0378c6f0212007400080b9025e05ac07d8dcf000e004452484711bf6200c54c87530d5a081a07dcc6f0b0a)) (q (ReplayFast.packedGroup 6 0x3f3a071c007040d0106003804081bf001c45740d3800e34d2068c00720ad033e0038bce819b001c59540cb800e0b9a059c0071281027e00388a8812f001c4a9407b800e1c5a037c007133501b6003897c80c3001c4b84049800e24b2017c0071329007e003898e803b001c00f899b003200c438b8011003a14ac2988001091200bc325882f0b320524288850b080e184c59e815e805f001c00880190e2e266c4b8801f003a00c429880010a7a14ec295802f10c2216c43387ed0f421ea4399804912c6166419b831300da04bc030406d800e258c24482f305ea1a7c15182a104da125c3c484fb0742263a030c0070062258c19b84891336004453c85110dae142c2038b3d00d203340a08101202a005c4a9836303610126244820f167a018428884070a4a3b2402440618286027c0a5404994f22e4436b8121002d00be0038019006214c4000852b003e266c454801114fa1b4c0468319041e19dc59e898f1e9e204c131813d002e08340a48147024100760038971003200c46f6808d005e2bac37a86f912a6192c197848d003a0144024841300c20c345a383eb0f1200046d58471014901860038be9035e0fac4964049800e0b3c5a880af1152114c18c86d310ca1cd43b58564803b001c2508d3d132a202c2c08a690d9e1b4c310801c805f001c4b880af115221bc436887304161e1c534873500021b3c3698b890ace15943108319125a0694231841d098222d410487390fc616341cd858b008a40945fc84e107e6250434980c9043a32b200fc007133625c400c8031115200444be88c108de02bc6f6808d003e00040248319005e0194209840708a616e44ca8ae900a221bc436877f0fda29a41b68b6a80a32d4416785e4809311bc3698be910c2216c0d781a90fda2b9c51e8a8b093212f408e8aeb059e099a017c00711520c64292832f0df222cc43788730fda1cd45b58ffd0aca10ec04c401f88de0064018820b16a21be400f859710b620245e886d2803f001c00c80311bda023410586f9065e2c04325846f1152057403d8759131e054c2be862b0da600760678c168033001c375801d0002195c0368109002201bc00f8061005e205c00c80491152266c4c7899512fa23044b88051015e02941cd809716d501263758817003a004400080c5016626444bf899712e603cc5a986030092220a062c0271142229444a88990bae2f7a059c0c512de33d44b4859f016625b2062c0c51a0e14b4297897b0bae2d4c5378c311096214c18d83190746003439a80c7813230a2062cb99017f00345264051800e1bac40b801d00220004454899b131e26544be88c112e202940578603012e3e841d080bf101a202c5738a690f9214fc7168051018d02fe00388a90aca2e24231892d001a01243fa88ff07e9025e3f48a450fda2b9440588610a7e159471680988033001c3758817003a004400080191152266c4c7899512fa230404b8971128202942b880af0bb20244229853503ee1dd43eb875b013a02fc3f48a4514262b944058a21019502fe0038971118228447d080c307422e246da80728033007400086eb1e521aa442588511092214c40a8a450f9229ec4fc8ae50e6a2b7c05f899112fe2a6c4cb89730032250c55680290a7e232462f8d7d077a19e205fcf290d52212c40a8adf10a61cd45348a450022031405f897b12de14b407340c581d225b205fcf29002229bc18c831b061a1aa4425881515be29a453e86cf0f92205c311857108a626ac3ba80b107fa185c30d8585212e0acc06480be816313c427c8189175500be593802e812f001c2c2861708160ff4008899b018e02c43e380cf0e6e219473c402f80da042400f806100de195c0178129003a000432b810900da01bc030801f00e200bc04b80bf8022046c05f889912f224942eb8b53035e2e6453788530f9614bc18d83190e6a02b205fc4770a5a2e6444289290ae202ce5a980a5109605fc7b24097800e00444cd897d118204a44968a8d035e254c5f4807d05a62db2017c007003a00040388493002200bc4cd898f12fa23044a080071152027423b80a5012202bc2298775012e0ef401487f515ce29a43e4880d14fa13d43a48134812f14d43e6849b074a025c6c187910a7d02be18d81ad17d102963118f650aee202c6c44097893614d404c87cd0aca0e941a7880c812338b44d688fa811333cc23b80a71afa1df43e384f481030ef40578db0805f3ca4354884b102a2b7c429873510922b9442889f914f61f2400e800100e20044017899112fe2a6c4a185670ae211dc0148a211d621d242b281ad09e213d41de80a5082a19e2017c0071e52004400e800114de0c34040808900fa3f3c01782b281133ca4354884b14d2038c04b40818fe6022484b86190d46075c2d48eda80e3001c0088995114a265c4c6897b08ee14b45cc892b025224fc7948e0517ea29bc42588490c4a188c18d87c915ca114c0bf84f51afa1e2a030c06f0212195c04880b30cae01bc048848d03720204084807100c216144d483ce80e327d40088737002e1c3474a852b025e01c400c8c4310050186234848d00c20f244ff40618aae0074084852100c20244081865700de02fc03480cd1d920c9c157821b042e1a3205fc403086a0f6c23040b393ea136448782dd0c7e005a055c1e718ee28e42248652812302fc0368109003e) (q (ReplayFast.packedGroup 6 0x212c4248855147a270c399895921021b2447b903b160a0d241a5844b0016179410a41318c5a011c1918ad1061206240bf90a4822718b432a858103ea38fc104861902e60cac7e18189031e061c0988201049e08bc1b182b3002e03247f481130345056e29886c702b604ec3bb8a4d016f11c452280b6842f2c5c4a44215835e1e540c142138bd20f3474e420d835a05842d6837b06ea1f8413485e481fb05b407e81b7836e05da0fbc05f0a9e2f4a06dc6cd05d2036c19781f6816f1f2424c80b71bf507de152805f06e9029e5a887fb0ed6029c2b581af04cd043e03a81ab0f36060a07ec10f01fa076456d84d683a3074435241f382fe07ca0f5ca811131075e544818902fe0cac65041bb92f2175c4bd41a19cbe1ff20c1c37916520dd20c0c9bf0262019c7e14131937e07da06dc3eb01b5042e0b781ea811f26641f68b18811706b45854089870e13c2035c585080a185a02ec1730002011e1068149105d010e425884910aa1eac51e89c315ca1ccc52f83731162264c4ab89671302046c14d81810d960bc423b8083026226ac11c808a8037006c195851d00d500ce0dd802480373e3400d867101ae017415990970fe6190c01981511dea060c62e851f0a3a1b6c047836b1e521ac44248a3d1386297c398401b9f1a00cc77a8329003612144ef8c5d170a3e8c4298735109228f442587c90c861b6c28f8183009603ac08284770d8e150477e84f10c960ff430d824f0421006e77a832918ba02247c68ef50c8601f425384a901760ca40c180330036042c02383c50c1e084c0eb81a1008635341fb4213914e264a0ebc11b0bae316c49541a18c1e1aac4248853147a2a7c52f8ad3126105461978ed50c1d053e2eb8992821729942664105932624c44a28083199d03fe23b86c714be150473e40eb81060d92073c0830ac9023e7a382310266023c111814f0342084a00dc183033e317428f80e1036a0ca4023810b06c6006c0d140e18b0a20bc64e8f01081608bc00b40898566073c07340838a5a14c44c040338c8600cc19586df00d70ec45938485139100ce07587f30092190c04f81af011200cc035801f01fe317424286db170a277c10880b3212e00bc708808d0d96020c03680e908ee03842b340838106041207fc6e91e6618ec06c82b3055e0b4c0eb408981d61fcc02481af013e00c4316806b0dd2007c0c18c5d0a3e12143638531170a277c059802f0ae21764025806d08ee287c2b3880d10122b9c51e825d011200ac02980fe80971364593807d202e40541e4804b017205442684211964e2efa075c643012e3e343168031042a035c108818318ba147c36f89010d8e2c5c29880b310de21b43d087c901d6023406f85810caa3c0412780ce81d708c409987d1025e03ac78e421181ae08447e142159f1a0344018862d012e01240d7821515ea060a023c6430dbe317408180cf008e039a10ac097138a01b42408ad11f861ba4071808d061a1b245ae87bd0f761eac51e82f3162e04bc0b9800080d718f419484851f86017403586e900ca019c1558cba842720bc78e4211876212ca107c58517510836104814a84170664083420982ea161430b4207869a193c0f485fa840716140a5830883eb160433481f483ef07dc30b42018c2e18e40fbc17300d107d60bc861683e705cc0ca41ef828600020f6c4770d8e2c04167854b1bd62b2c48941eb8296064a0cbc19705a1078616a8ef283bb1c5441941db87f2117476c41d5814212720e9c2af0566074c06541cb90262e22028ca3d151601420becb5115261a3a06dc3231daa2a1c06d82af05660b4c84b40358bd200d20bbc17d02ee005a06ec0dd01fa072a0e8c583202a35920e5cd6100d905460cd815083930dd40d5c1ad035207e2098c7c90f56240c0988fd8810f02f409c408386ba3dac0418087006619bc24686a50b0a405422782d104fa3b5430d81a100ca10940a886e9054e02e2082c9d90356283437f8ec3020a0b3416981f483570bac246870d051a1a942c290150355070e2c182d520fe3d4c0dcc57b04a106de087828307d506ce0bc819481171a6c045419185a606420afc5d902bd0136361804c81631a7c058415d8bbe057201acd5300690176242805c83630b1c16440ef8afe03ba0d3c4ef0a4d06962778522803713bc00d414f89de053a0d0c4ef082105462778150833f13bc2ad40018a1e00020cac5090001064e28580008297052c000418f89fa00020c6c5130001062e28b80008313146c00041878a0a00020a1c143000105260a48000830b140400041838a2a00020bfc519000105f62a8800082f3103400041778a9a00020bac40f000105ce203800082df0a5c000416d891200020b3c4830001059636680110da5022e34e808a8047008c0b941638d8605fa0afc00f03b902c634c80b082bb18ac140415b8d8e05720abc471112d04663638284806b00d408c415580220e420a9c66b00c1051e0868b48818b031404f405d865201720a0c5d71f7104f616a8ba282771b1c2a34139804e21c2012c02510b104ce0338f0e82573f1c01840b585aa02d2092c4d90c0d04863018224823f0b7c158411d8c6e0f0208dc8350061010600c8040822b34b4037410d99b200c2084c857013d041e28680008203144400040fb8d921be2079d01505a1001e00384fe81d3001c46040e7800e) (ReplayFast.packedGroup 6 0xcdc15b862d0036014c07d88750e6601940bf86e9061a2d7404a8049030206dc07d886f15ce00bc3648061013e01b4069846f116612f415182a101d901960008031004a06140c3808d066e03ec439873510de2b9c00d80610c5a0cac7e18189171201a40248b8501ba2d0a029c185005e061c04683370d920adc316852b01d214ec29b853d00a605b41958fc30d4a06242c2901500d2027426884d716420eec5c280b3027a176402481af07c6019437b8bb515890196325864f0b8a1d9c078868d05163fc43b4837880bf18b40c7862d008e3ce40b7805f00ca2a5411982031889019679c83070462043c374405f8c5a011c79c907302f9014e29580e902da07ca012c001006204c404686c9003e044c017857101c6025c068801b00c2027c01286f9044e21bc436887310ea11cc23a87a10f561cd439981f11a26000c62f81e70d7e1de43c780391b0e0bbc1164025800200c4098808d0d92007c089802f0ae2038c04b80d10036018404f862d0a5603a429d853d02da07cc7e1818900d208dc01287ad0f7e2034437815306921b242b885e50d1e1d5c3bb878d08a60e8c52384750ee604dc02c82f90f3e08ec40a8a450b2a1c8c8348b74804b1e843a9877303e1000602f801b12ea264c08d86a910a61cd442889f901aa061c4b381851332009419783350666014c62f8001032e05842b2843f158900063168fc300ca05cc033864b0cb620bc00381770336076400040678c5a3f0c0b98067030e03cc7ac827d1e39014e0c3896706660cd44c9811b0d52214c39a885113f22664295806501c22b1422385e502c21f8402981ad0b590386225872a80cb18b403281070c960764003402583ae25d44c9811b0d52215439988530e6a21444fc884b148a20544cc818712ce054c152802501c21b7c5c4893105aa03f415784c9130103864c988b10c5a1b347e1841302e620b478f839b111100964c9811b0d5221543998999054a061c4b3815310a227e44258a45116218b4366852b0212001c56281d90776111c083818902fe01a4070816103be079401240e18a5605ec29c80e1130205b475141078c5a3f0c083806502e6082c41741098a56075c08d86a910aa1ccc4cc864b041201940c4817f0dbe01a4084826b06f206bc49882d5119a0ab2084c44b0d5221444fc88b10212194c29c88311302130407e87cb1261017e06a81870036017c8068187066e256419b8187030a25845a988530e6a212451e885113f2175c1a0833f065e18b408b8c5f03321bbc1a28ac503b2065c7e1810702e603cc32d882f02ee066c000ce03000103ce7e1817300ce08247ac80f30cbd065e5a988530e6a317c84a8160820f18b47e1806502e620bc0cb8106833315c42eb81870c5a28945f9864b041205847e1806500ce05cc7ac8f1d0cbe09f40794161831205fc5898108822f0cbc379902f068a05b40ec86a502c20b4205ac2a50211017e05a81a301aa16bc0c3862d0d9a1ab442588511092215452287ab13f228f4399805f0d923314619834b02a60d245498abd0a56192c347806504121ddc0c4817f00d208dc08488a112f205b43529015013a15bc26b8b21026e1c7c1dd82a105f206f42df85d51fc63ca2084c5e50eae1ab44258a450212175c39184531df61f2c5e1405f90aa1ccc4298735109228f442889f912be22442eb82a5022e2c6c0cc8fbf0df6317c326805f0391066629586ed205e2b140b683bb0d4a135c0b0c5852029045e42a8733054a175c4488853153e212451e885113f20adc37b86f915262d4455e8d670c9640bc2f285f1041203f43b28921013a06bc3e580f106ea045c0b08452816b03540c3862d030a02d44b0418182e605fc3168065020e20bc0cc80f8816b1b24356884910aa28f43998cc518662a4c1a5852b1f62192c2f6806504d605fc1bc81af125602d409e40659f8601940f986a30301068e06a8187003625b44ac818512de175c364889516a62144424885516de27e451e87330a7614dc29e8d6712d21a3c07e892303432d743e58264830b18b432a85810c2e05cc4ef81851f85061e3168047030e063e0bf816f00b9061e3dc8f39060a0c240b783550462005c0348179031207ba0bec1f30326043e0c4806881ab006c36680d5116225d44c9895702361ab4425884910aa29144e1873302262664098860f12ce0a940f8903b03ce054c012c10f19f200920a9c1ad06220dd2012c025105a0502087c5710e4e207c4138141146a0e8c31440d58262183c00d811302a61b340be86970d321b244a3895f112225843568d970bae2124429885501aa28f439a873303d23bec152810f0df6317c32681ab03ed043e29d853d021d05f609886ad1096212451e8cc10036044c09881530c1e061c0c79031034618b429585371ace05f40d0853b0a7a178c3ea85e50f2a1fec23681f31f860624034823703ea253c44686ad0e52214442a89f90e66057c499823703f6073c0c18887074606aa0fac53d0a76359c2f287950a6e1ab46cb884910aa0a444e1873306f206bc00541a38ae216dc2d8894f183a314a0d0c69f05360a8c150894f111a1b642eb83a11861063e4a3895f11221ab42eb8571109621241038b6f148a270c29d853d0be200144d587731cb1001634f8e610009061e4a889610d5a0a6c21488490a7a28f44e181a082a725244b78153067a)))) (q (q (ReplayFast.packedGroup 6 0x1a3c06a813d034203920b4c0d51e523e8c425885113f2212451e88530e6a04f461f881515be29a44b0896712be248403090772162072a06ac2d309022c9c352807d041e40540c880b902d203520f4c9611122259c04a895e83cf19ec03941d78c9632aa0e6ca6912160d2c032417f81b6061c75a417d8c023d8a016c3550059046e4b08e01126904262d780770d5903ee32a85d080ef214c39a8849147a14c407d817f03ae046c2f640118336291406d816102fa01dc0848db901f607342da8010828b062c03440a7828a02e2008c011014d07960088206834f0044350405180220142000c001034d078e0088b6e803b000400e40af802202ba052c011014901c6000807083bf000455d400b8022002a0eec0110ed5075e00882e0839f004412e41c980221ada0e2c01111a906f60088bf4836f00441a841b38022203a011c011004500e60088038835b004473341ab8022397a0d2c0110d75068e0088a248337004425041998022152a0cbc0110c8106560088b50832700446b3418f8002298a0c4c001140d061e0008a6a830b00442bc4155800205520c0c01114dd05fe00882ce82fb00047fa417b802241520bbc011213905860008fb482b70004807415780022d5a0a8c0012015052600887fc822b000408a414380222ffa03bc00100ed05060088d04827300447654137800226da098c01114d904be0088e56825b0044574412780222a4a08dc0111a7904660088750822f00443fd411380223302087c011192d042e0088abc82130044576410780222a92082c001115903ee00886f481e7004437b40f1802213c203dc00100f503b6000895480df000403740e5800224ba071c00112e50386000899681bb00044cf40db800225fa06ac0010659034e000899081a3004436740cd8002250a061c00112c902ee3128562800f32640f48006816f00443118bf480bb0634317805c80cf004403340a182ee02760bc8100812b00442eb86ab109228f442889f900c2212c83b8571102a29a404a88550e66027472d8341213a1f940c1409d8022175c5a78064812b004431286d1048e1642047c0110bae1aac4248a3d10a227e4425808f062e29ba047c01114d2323c2eb8571144a41dc3a087211d8901e600886ab109228f408c8b4f08a500a6008853108ee01e401440898c42160432a85e90ba101fe0088ae5147a11dc2a08b011516152c16785ec80f302240f640678a62303a032c01102590186008864f04dd016e0628052808f050c637804680a700ec3544033946a3c7c124803280770034425402b832a05d4085401180020042012c0430d51006e02186ac802b05b40bb81b30326052400b401388e23292004c2d300fd000600c8025002615f4000801b0012018423880310d8e14c400a808d01ca00ac65c886d07fa2e82012c009003e000400d800900c211c401886c70a620054046802b098a21bc436887302ae1fb43e487350932125c67c8dfb09e22e241d080a108720ffc061875f0fbd0056000801b0012018423880310a620054191803b0fd2202424c8b890176223c02440098002006c012897508e218b4356884b148a125c1cd80090afa016a004c001003600944ba84710d5a212c522849710a61cd43e48849001222c44c98cf90742014c4b386cb0fd601942788dfb0aca10e41ff80a104f5019636584710d5a212c5228497074233e408d88530e6a2ab442a87331092002445880830a5e1acc10689990ae226ac0ee80a30eae1f8435c80c280a7006c012800112ea11c4356884b148a264c67c88550e66002405d88b1002a0c8c15782d505a6041449886b3035e269406d8998808714c423886c71096212442982e1148a1f2451e85970e6a073424b84f1059e15141c088ea804b0054000801b0d5a212451e813b004a212451e884b0f921b1c2988a5f00560cbc4ac8a87025e2e6456e835f1245009623885310b2e00ac0ad4015802a15f4000801b0ee20094018806101a2025c0598531162e1b1c238886f10da21cc3d087c90e6a13c45c483fd1c7e195441780df00a5009600a8001003600944ba84710d5a212c522849707362aba012c02500021b1c00a82e91fca03942ea8ece804b000400d86ad109228f410b813b08e214c40ad8596802b0004316801b004a1b2c021803100c2007c04b8531005611c4113801510d9010e3658fe505d2017c4ba899312ae11c4356811b05362eb44248855186226ac4e187eb0e660e8c2b8812702a6266409c86b3061e010a00ac7c90ade033400a405f8a621b1c3568849147a085c82a84710e9e0b842cb40258002006c012803100c2034404b808d0a621b1c2388b17064621b443987c90e6a13d45c4812f150e2e441b4805382f621bc3d087ed10da11c40ab8499016e049c03c40258002009430788a712cd0096000862d00360c8c568802500a625d42388b99175a24c405d8ea91fb6425c18487d102d6078c0d24053804a0c8c000801b00a61acc52586c7042e41543a7808e80a71b1c3568a4b10961a843e480fe804b0c8c000801b0d9a00944588975132611c4041852f0a66046c3568c31175a1acc4298855074602ec4cc87350e663aa4157820d038a050441682a51caa05440d7909705be24c2012c5310003000402981870049014e000805f004b17d407240018002007c0128185005e15c40188187011a) (q (ReplayFast.packedGroup 6 0x38c069803b019a3814429873510922b9451e885113f2212c06e8115000e03dc070802501fa064c0084045800e00fc06b802901a600ec0668e05109228f406e8a5f0c66061a01ac96f027600d2014c03b0222001c01488b1132604344a2812b1096214442980b714d21f2453d8735008a00fc0858981010638b40738477011603c421c8098808b02dc458897502aa38b40c081390176114c39c87e3008a16340e38727186100a603d803b01f2016c01480530bd2018c310858101f5014e0888f291f46212c4248815147a2b7c0298216806b0c6c032402980b601542d78035114e1ab442588490f9228f457282ed0de600a40d34055800e3ca47d1884b1092214c40a8a69147a2b9439a8adf0216229c17682730de6069c63f817b08ee42c402a410b81ae24246c683b100033b240008229064d016e003865100b603de2f481c301ed016e0888f290156016a07cc07b007603e408085e90269040679480c281f3001c16a80d50baa3ca40dc80f782fa0d5407c40d582de0272062cf511271016e354884b102a2b7c4248a3d10a227e4534893712da25bc0ca819703fa02dc0a38064807f035c0b384e71db612bc0c5818d075201a40a58132807703dc08581110252016c06288b112ea00ec01f40c58252017a055c47101a9016e085812903f6044415b810105ca045c062805b001a06ec3fa886d0016004c52f82ed0a820664565827301560f0a085c11b01ef034c06e81110252038c090818701da1ab4425884910aa291451e89c30e66043c04dc10b01e6049c07b809a824304a407180dd02020b9407081610bae2d4c0f1884b1092214c19f8a3d15ca1cd4008410185be17ac6318ab7038606c2061c6a9109228f4003804702de030c1848b91060a0cbc54a8369196e04040ce864b0241027600380470f7202720a3c813015d046e00381110252046c0a388b11326255c4ba803f109621244298a4514d2270c39a8155027238b40b28623017614d418680470ec61f8c00283050b5a04bc19781a908de11d46fa41478236180c09bc07b026b001c023816f026a0c245c88305152a0da4080819d0c26048630a81750c1a2dec100411b8252180c0fd82e50cc204840b78117023604dc0a78444826f01ec0038047026a0c141978355002e20bc23481790d120404310852b145904d6003830d1d9211ac00380470c5e05cc34481010c9614ac5fd411b82221aa44258815148a29a456f809d1302264c40b8155035a18940978b6319f214d405186fc813b030c0038047060a0cbc1aa81e3002e14ac04e4117912a044e4ba896d012a25ba06dc96f0bae25b206acc31004e014a061c30d030102ae2eb85b319ad024e2fa8c7280eb11a432c868c800f006403a80dd02a2001c0498eb50d66036a01ac4810069024e03a80dd0186001c3568849147a270c6198cc50c9614ac0b0821302da07640e88136811301ec04480d080eb006400385e9012601d4356884b14d203443108849147a02ac42a87330c1e01ec00386550d160a2c66f40b5891a00d2055c967205e044a049c07b000e1ab44258a6901a218842f485810caa19845d3868b11ae0a6203cc5e90b0219543308b1d174e0f1c12c848500fa0f7c1ec84ae80eb1acc003406781ae139c2428d84800f0064003405980a6248a003c05900ce001c04980e10ee203342ed802480b3019c061800701ba03843b880cd1c02212451e8cc500b20582033d05d00ea001c3b880931b22019c4488959023624d4238884b10922a642ed8181037a291451e83190636151409d819300f2171415d841f0ef6075409a409384ee001a033d05d000e01ec03386ad109621245348a3d01a2055c310864b0afa1dc4047c5f50ba101d66c8896080cf0164003402581c6009406e405982da1e2201cc1eb1129001e003803901c2030c06e80d30bae1aac4248a3d02c23312003c0070072038406180dd01a6038c2eb86a91092215451e873306920d2c0cd815102a602d201cc0391e523e8c425881514d22b7c75b8eaf204e15c44258a6901a2188c31288530e6a212451e885113f220840d180d11026152201cc1fb0d5a212c5348eb71d5e175c5348eaf1d6e205456f8095204d002e0a78998800f12d406a800b011e3e8c794884b10a2212454c881513f228f456f8039000e25844a38967126a257c2a288fb021e019c3a040399e523e8c425881515be21244e1885113f229a401c80591332255c2138945028e15c414d80b7121623ec5dc89eb098211241a140599e523e8c425881515be21244e18a3d10a227e402c898d127a07044a7405994d2323c02c8951040a02dc485834b053606ac29d81f880b329a464781cc80733ca47d1884b102a2b7c4248a3d10a227e44b0894712ce24d44af88fb021e066c3a0831b0301002e08280e10186037406980ed02b6175c2b8829b03ca1aac42588490f5628f44e18a5f01e6049c1a580591a2601d42e2800b01261e4c3bd81b7007208ec51a408f83f603540f48c3f025202ac2eb808f133102ae4a78b8d1251023e6d0892a800f1aac4248a3d000e264c2c9894e800f1aac425881515be21244e18a3d10a227e40c08315062e023c4cc89570ae20a6c05b8007022e14d42a7847d106e02aa047c08f0a62081206ac169020a038406180dd01a615c42eb86ab10a2212442a89f9147a1ccc0d180610696) (ReplayFast.packedGroup 6 0x2403e803d014d00260038ec9061a10141cc861d07760bfc6a08164800b001c081803b09b2120400185d5000e105c0028ec900d205ac4718b91060a0ea41b4819d16f5001626c8481076211ac257812500f9000e00c800300360054002800910520622004c0050012000a002c0150006001407080dd0d5a212451e819310a61cd4572884b1382038c00880dc802b000c00a80071086177c3b88655001221ac4f0804507b23a72004c0090af6177c32a815d13c20f642e44015804e006c355884b14d229140018015006a00cc02a4015804e006c00a86ab109629140f5849314d224c463a801b12621aac42a87331096291400185871f5e06bc0de841f039222d201ac027002a1aac4258a4503d6212451e8a69027203547538b93009a151409d8dd90496064c2f2841f08a500ce753830d14ee074a013c003002a00143b8897512d201ec0eb8052802b2704001400584ee000e00c800700060014071801b0d5a21543998849147a03740c78043032a011c00a80e1004e0cbc1828ec9064205cc2dc402781e62c0c0a440158006037400280e30036039435688530e6a212451e818f020e065402188550e662b9442889f91096291440a80d3020a001c03080110bca178c34784b50f2a1f5400a80cd02be1ca44d28cf908a6395442f401583f6016c0c38182800b004c001801901ba006c35588530e6a14c40ef40038032001400186a9109629a40444005800600543548849147a19840208027000a1acc01c40278006010433080c2802b000c00a807b0b02001c00d85e900f203ec0658032802b004c00185af008201dc3554013800e00dc01140038032000c00d8015006a009c009804b0d5200144258849112a248c4b6896f126e25a483b81ce8097006c0018975128a264c4588999126226045ef87ef1c0a15c41d183a1018202f442588511092126c40a8a7b13f22b942c8855f03fe14fc05d868e804f000c00d8fa31096205456f88530e6a2124572885113f229ec5348a4502de005401a802712ea25144c98999126226047d787ef027215c411f87490f9605041d080a30cf100d600a80031f46212c4288849102a27e451e8adf009607140c0824b000a25d401a896c809705b4001801b1f46212c40a8adf10a61cd45348027128a264c4cc89310122333c0d787cb027210f2013c003013a040200ac00700063e8c42480150046009c02640338c5e0532013c00300363e8c425881515be214c39a8849147a1f2400381c5030203ac18680ff132615c431181628047059c02e80471d920c2484b8210802b0054001801b0196001c0e281810c420c3410790610f6a425c0674015800e0034240800f82b22c9c03e80b9027e012a006c48100ba011c7648b91061200541188144800b11c400382e90d520604618884b06360c640138a4514d21f2474f80d1083e015c2e087df0ef6050c1c081e68007006400d803300061aa4425881515be214c39a884915ca29a452281fb0226001400680c3102e264c4cc89311302255c0d788df134a38b467c80ac800b006c354884b102a2b7c42889f90f9229a45228849000e0ba40098e9f1d4e013402c81390632125c06880bd083e008c45a80570b82003c0c2812f0fbe1dec0398447000900360fd80330036000c354884b102a2b7c08988530e6a2124572885113f229a4522816f013a205c4c98999126226047d78bad160e38b467c80870aea28840634003896a00cc0fd800300c61aac4258851102a291453487c913f22b7c08984711d4e0344125800d1d3e376409c80bd083e22d40548535025e16241d081bf0fa60a740d985bf12a1018e001803303f60b4c354884b102a29145348adf02e2044a002c3ff0161000e003803303f6006c02386a91096212442a8815148a29a44e1873315be016c06189751326266449889571c5a15c48458139030206bc29a854f061a00143cd830500060cbc0c1405b82da0b4c01687b90142005a015c16705a62e14157820f0056036403e8ca700d20eb4666855c806706f400c80370d56212402d8033009b25ec03f8998806700dc355885113f22124572805b1096205456f87c914d2124c0fd80631302264c23b86250c4615c4026853f023220dc04081770a6a00cc3e683a480c707ec04a897908ee150407a405b8d56212c40a8adf109228f400380370076016c4a88b171331016e003803b0d56214c39a81fb0036016c4c989310c46060418d80bb0fc61ae202dc849147a025458b894e8077120416986a502b2161410782cd00fa048a01bc167000e006c081805d008e3b24034830501b2062c772402992f215040bd402582de2e6a00dc019003600a4003811f019a016c01280e101ba019c01d80e302fe03b401b8acc804b176c033802480b700a402ac16f0f11014e315857d011d0116315857d1cba047445f4039929239044b4401b8052001c0338111008a006c45880bf12e9006e0038029008a00ec033811100361ab44258849148a28f401c800d042d006e0298029023e019c00d89370bb602d44b7401b800e00a400d804480a700a40338007008a00ec08886ab109228f40558216808b01ec08f862b0afa011c049808f02de0324478882e807703bc4f181e0805300a402280e301a600ec0668e0510aa1ccc42489c3147a212c52280dd022206540298187013603b2029c029008a))) (q (ReplayFast.packedGroup 4 0x600180090016007406b8f991b1a021421780008017000c004800d003900260018005011a00c419b8313003a00240058049035e0692005c00500060234018800b00060014059813d1b92037a004c003006204a4004400b81d237b2004c003000a01246d0808c800f000c04f400580de000e00c801b000e039406e8c5b000600940024003800a001c00181150cc2006c3598188800f002c0048006801700640048003021a001400d86b30d5a031442985dd0e6a3ecc47240098032002400281090081002600280030baa01043308136800b001400480078006175400d80070afa047431589e30126397414c8ec900d201d409f8a31002e0c141aa80ca80131dc4002c019003600243568853153e00844258a69148a002c001800501b604c40688011049606ec57b8b6b035a162c45a40118016000c00480051e52175403d86ad109629a406886210022017c09a40118006175400382d3005a276c4178b3f002d002e00580028013000c06985d701c1001600c80031e52004c002800900061ab403888490bae28f401489928013000c0098f29000a06ec23b800702061754169848500f6067c0049029055e036403e8c6f00d20ea4035840508d610d434984a70432076a004c0030baa006c0038ec906420ec4317846b036a1a244178355009e) (q (ReplayFast.packedGroup 2 0x367a005c00508ee04b42a080a500163d94405886d0e92077443d400b800a001c312854908a6014440440098012000c00e40098012008c001803100120004036803f0092059c4e2809705a63dcc02e814502ce0174764802a8003000c00080490062002c298800d0f06025a006c00300160074240800f0011) (ReplayFast.packedGroup 1 0xc00e86650032000c00e827700060004004802f0006007c001803100060014003806d0a8211dc052812d015e002c19f864f1f7e128c43983190132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454613 : (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) p2454613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h58 h59 h64 h81 h89 h90 h100 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,(R (R Z1876 u5 5) u53 53),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u121 Z2093 121),(R u120 Z2899 120)⟩,⟨⟨Z513,Z3995,Z513,Z513⟩,Z1468,Z2307,Z3247⟩,⟨⟨(R u7 Z694 7),Z4131,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1647 1),(R u121 (R u117 Z2525 117) 121),Z3488⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3787,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1000,(R u70 Z1935 70),Z2753⟩,⟨⟨(R u1 Z373 1),Z3925,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),Z2145,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z568,Z4018,Z568,Z568⟩,(R u90 Z1513 90),(R Z2376 u112 112),Z3321⟩,⟨(R u71 Z732 71),Z1701,Z2583,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R u7 Z1971 7),(R u120 Z2792 120)⟩,⟨⟨Z434,Z3945,Z434,Z434⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z613,Z4045,Z613,Z613⟩,(R u32 Z1544 32),Z2394,Z3373⟩,⟨(R u1 Z808 1),(R Z1768 u36 36),(R Z2619 u59 59),Z3618⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3876,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,Z2005,(R u120 Z2839 120)⟩,⟨⟨Z478,Z3973,Z478,Z478⟩,(R u90 Z1416 90),(R u100 Z2258 100),Z3204⟩,⟨⟨(R u6 Z650 6),Z4084,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1581 u96 96),(R Z2432 u112 112),Z3422⟩,⟨Z907,(R u100 Z1832 100),Z2675,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z977 u28 28),Z1889,(R u117 Z2732 117)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3905,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u121 Z2102 121),(R u120 Z2906 120)⟩,⟨⟨Z522,Z4001,Z522,Z522⟩,(R (R Z1479 u89 89) u125 125),(R Z2323 u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4138,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1661,Z2547,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3811,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1004,(R u70 Z1944 70),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u1 Z383 1),Z3933,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u90 Z1309 90),Z2161,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,(R u90 Z1525 90),(R Z2381 u112 112),Z3328⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1721 100),(R Z2591 u122 122),Z3589⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3858,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1076 6),(R u7 Z1977 7),Z2797⟩,⟨⟨(R u90 Z450 90),Z3951,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1365,Z2201,(R u57 Z3118 57)⟩,⟨⟨Z622,Z4066,Z622,Z622⟩,Z1549,Z2399,Z3380⟩,⟨Z852,(R u100 Z1777 100),(R Z2641 u123 123),Z3629⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3880,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R u120 (R u100 Z2043 100) 120),(R u117 Z2844 117)⟩,⟨⟨Z490,Z3977,Z490,Z490⟩,Z1428,Z2265,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4113,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1585 u96 96),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3432⟩,⟨Z916,(R u100 Z1836 100),(R u120 (R u100 Z2679 100) 120),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R Z1900 u69 69),(R u117 Z2739 117)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1186 u56 56),(R u121 Z2109 121),(R u120 Z2910 120)⟩,⟨⟨Z527,Z4009,Z527,Z527⟩,(R u32 Z1484 32),(R Z2328 u125 125),(R u120 Z3292 120)⟩,⟨⟨(R u71 Z717 71),Z4151,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1679 65),(R Z2563 u58 58),Z3522⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,(R u117 Z1039 117),(R u70 Z1950 70),(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u65 Z403 65),Z3937,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R Z2168 u122 122),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z590,Z4031,Z590,Z590⟩,(R u32 Z1535 32),(R u48 Z2385 48),Z3337⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1730 100),Z2595,Z3598⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3862,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1091 70),(R u71 Z1993 71),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u90 Z457 90),Z3959,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R Z1374 u89 89) u123 123),(R Z2219 u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z630 u69 69),Z4071,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1560,Z2421,Z3386⟩,⟨Z884,Z1784,(R Z2645 u123 123),Z3644⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3884,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1129 7),(R u57 Z2070 57),Z2849⟩,⟨⟨Z500,Z3981,Z500,Z500⟩,Z1450,(R Z2297 u46 46),Z3227⟩,⟨⟨(R u70 Z674 70),Z4120,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1601 32),(R u57 Z2490 57),Z3437⟩,⟨Z942,(R u100 Z1846 100),(R u100 Z2683 100),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,(R u6 Z1915 6),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3919,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z2925 57)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4013,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u32 Z1496 32),Z2363,Z3317⟩,⟨⟨(R u71 Z726 71),Z4157,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1687,Z2570,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),(R u7 Z1962 7),(R u117 Z2787 117)⟩,⟨⟨(R Z417 u89 89),Z3941,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1334,Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z607,Z4038,Z607,Z607⟩,(R u32 Z1539 32),(R u48 Z2389 48),Z3352⟩,⟨(R u1 Z798 1),Z1744,Z2613,Z3613⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3868,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1099 70),(R u71 Z2000 71),(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u90 Z466 90),Z3965,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1409,(R u100 Z2251 100),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4079,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1575,Z2427,Z3413⟩,⟨Z898,(R u100 Z1826 100),Z2651,Z3663⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R u57 Z2078 57),(R u120 Z2891 120)⟩,⟨⟨Z506,Z3987,Z506,Z506⟩,Z1454,(R Z2301 u46 46),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z682,Z4125,Z682,Z682⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2503 57),Z3445⟩,⟨(R Z950 u81 81),(R u100 Z1850 100),(R u100 Z2687 100),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z973 u28 28),(R u117 Z1881 117),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u71 Z311 71),Z3902,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u121 Z2096 121),(R u120 Z2900 120)⟩,⟨⟨Z516,Z3996,Z516,Z516⟩,(R (R Z1476 u89 89) u125 125),Z2309,Z3257⟩,⟨⟨(R u7 Z695 7),Z4133,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u1 Z1649 1),(R u121 Z2528 121),Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3789,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1001,(R u70 Z1938 70),Z2770⟩,⟨⟨(R u1 Z376 1),Z3926,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1235 57),Z2152,(R u121 Z2942 121)⟩,⟨⟨Z574,Z4021,Z574,Z574⟩,(R u90 Z1514 90),(R Z2377 u112 112),Z3323⟩,⟨Z735,Z1710,Z2586,Z3577⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,(R u6 Z1071 6),(R u7 Z1973 7),(R u120 Z2793 120)⟩,⟨⟨(R Z442 u26 26),Z3946,(R Z442 u26 26),(R Z442 u26 26)⟩,(R (R Z1346 u28 28) u59 59),(R Z2196 u59 59),(R u57 Z3111 57)⟩,⟨⟨Z616,Z4046,Z616,Z616⟩,Z1545,Z2395,Z3375⟩,⟨Z814,(R Z1769 u36 36),Z2623,Z3619⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3877,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,Z2011,(R u120 Z2840 120)⟩,⟨⟨Z480,Z3974,Z480,Z480⟩,(R u90 Z1417 90),Z2259,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4087,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1582 u96 96),(R Z2433 u112 112),Z3424⟩,⟨Z909,(R u100 Z1833 100),(R u100 Z2676 100),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,Z978,(R u117 Z1890 117),(R u117 Z2733 117)⟩,⟨⟨Z315,Z3906,Z315,Z315⟩,Z1163,(R u121 Z2104 121),(R u120 Z2907 120)⟩,⟨⟨Z524,Z4002,Z524,Z524⟩,(R (R Z1480 u89 89) u125 125),(R Z2325 u125 125),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z703 7),Z4139,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1670 65),Z2553,Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3816,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1006,(R u70 Z1946 70),(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨(R u1 Z385 1),Z3934,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u90 Z1312 90),(R Z2164 u122 122),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,(R u90 Z1526 90),Z2382,Z3331⟩,⟨(R u32 Z751 32),(R u100 Z1722 100),(R Z2592 u122 122),Z3591⟩⟩,⟨⟨⟨Z188,Z3859,Z188,Z188⟩,(R u6 Z1077 6),(R u7 Z1978 7),Z2806⟩,⟨⟨Z451,Z3952,Z451,Z451⟩,(R (R Z1370 u89 89) u123 123),Z2203,(R u57 Z3124 57)⟩,⟨⟨Z625,Z4067,Z625,Z625⟩,Z1550,Z2401,Z3382⟩,⟨Z858,(R u100 Z1778 100),(R Z2642 u123 123),Z3633⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3881,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R u120 (R u100 Z2049 100) 120),(R u117 Z2845 117)⟩,⟨⟨Z493,Z3978,Z493,Z493⟩,Z1434,(R u100 Z2269 100),Z3211⟩,⟨⟨(R u70 Z668 70),Z4114,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1589 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3433⟩,⟨Z929,(R u100 Z1837 100),(R u120 Z2680 120),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,Z1905,(R u117 Z2742 117)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3912,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1193 120),Z2117,(R u120 Z2911 120)⟩,⟨⟨Z528,Z4010,Z528,Z528⟩,(R u32 Z1485 32),Z2360,(R u120 Z3295 120)⟩,⟨⟨(R u71 Z720 71),Z4152,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1681 65),(R Z2565 u58 58),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u117 Z1045 117),(R u70 Z1951 70),(R u117 Z2784 117)⟩,⟨⟨(R u65 Z405 65),Z3938,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2169 u122 122),Z3097⟩,⟨⟨Z599,Z4033,Z599,Z599⟩,(R u32 Z1536 32),(R u48 Z2386 48),Z3339⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1731 100),Z2600,Z3601⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3863,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),(R u71 Z1994 71),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u90 Z459 90),Z3960,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1403 90),(R Z2220 u123 123),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4074,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1571,Z2422,Z3388⟩,⟨(R u90 Z886 90),Z1786,(R Z2646 u123 123),Z3645⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3885,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),(R u57 Z2072 57),Z2850⟩,⟨⟨Z501,Z3982,Z501,Z501⟩,Z1451,(R Z2298 u46 46),Z3231⟩,⟨⟨(R u70 Z676 70),Z4121,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2496 57),Z3439⟩,⟨(R Z945 u81 81),(R u100 Z1847 100),(R u120 Z2684 120),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,(R u6 Z1918 6),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3920,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1229 57),(R (R Z2141 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4014,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1497 32),Z2365,Z3318⟩,⟨⟨(R u71 Z727 71),Z4165,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1693,Z2573,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),(R u7 Z1965 7),(R u117 Z2788 117)⟩,⟨⟨Z421,Z3942,Z421,Z421⟩,Z1336,(R (R Z2191 u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z609,Z4039,Z609,Z609⟩,(R u32 Z1540 32),(R u48 Z2390 48),Z3353⟩,⟨(R u1 Z800 1),Z1746,(R Z2615 u59 59),Z3614⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3873,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1100 70),(R u71 Z2002 71),(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨Z469,Z3966,Z469,Z469⟩,Z1410,Z2252,Z3198⟩,⟨⟨(R u6 Z641 6),Z4080,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1576,(R Z2429 u112 112),Z3415⟩,⟨Z900,(R u100 Z1827 100),Z2656,Z3665⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R u57 Z2080 57),(R u120 Z2893 120)⟩,⟨⟨Z507,Z3988,Z507,Z507⟩,Z1456,Z2303,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z686,Z4126,Z686,Z686⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u121 Z2516 121),Z3446⟩,⟨Z951,(R u100 Z1851 100),Z2688,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z975 u28 28),(R u117 Z1884 117),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z312 71),Z3903,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u121 Z2098 121),(R u120 Z2902 120)⟩,⟨⟨Z519,Z3997,Z519,Z519⟩,(R (R Z1477 u89 89) u125 125),Z2311,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4134,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u1 Z1650 1),(R u121 (R u117 Z2531 117) 121),Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3792,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1002,(R u70 Z1940 70),Z2771⟩,⟨⟨(R u1 Z379 1),Z3927,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u90 Z1306 90),Z2154,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z575,Z4022,Z575,Z575⟩,Z1516,(R Z2378 u112 112),Z3324⟩,⟨Z739,(R Z1715 u36 36),(R Z2588 u122 122),Z3578⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3841,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1073 6),(R u7 Z1974 7),(R u120 Z2794 120)⟩,⟨⟨(R Z446 u26 26),Z3949,(R Z446 u26 26),(R Z446 u26 26)⟩,(R (R Z1347 u28 28) u59 59),Z2198,(R u57 Z3112 57)⟩,⟨⟨Z618,Z4047,Z618,Z618⟩,Z1546,Z2396,Z3376⟩,⟨Z845,(R u100 Z1774 100),Z2632,Z3620⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3878,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R (R Z2034 u36 36) u56 56),(R u120 Z2841 120)⟩,⟨⟨Z481,Z3975,Z481,Z481⟩,Z1421,(R u100 Z2263 100),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4088,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1583 u96 96),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3425⟩,⟨Z911,(R u100 Z1834 100),Z2677,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,Z980,(R u117 Z1892 117),(R u117 Z2736 117)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1168 32),(R u121 Z2106 121),(R u120 Z2908 120)⟩,⟨⟨Z525,Z4003,Z525,Z525⟩,Z1481,(R Z2326 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4147,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1673 65),Z2560,Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3817,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1027 u5 5) u53 53),(R u70 Z1947 70),(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z2166 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,(R Z1531 u96 96),(R u48 Z2383 48),Z3333⟩,⟨(R u48 (R u32 Z755 32) 48),Z1724,(R Z2593 u122 122),Z3593⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3860,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1086 70),(R u71 Z1988 71),Z2823⟩,⟨⟨(R u90 Z453 90),Z3957,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R Z1371 u89 89) u123 123),Z2214,Z3158⟩,⟨⟨(R Z627 u69 69),Z4068,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1552,Z2419,Z3384⟩,⟨(R Z866 u26 26),(R u100 Z1780 100),Z2643,Z3635⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3882,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),Z2064,(R u117 Z2846 117)⟩,⟨⟨Z495,Z3979,Z495,Z495⟩,Z1440,(R Z2272 u112 112),Z3225⟩,⟨⟨(R u70 Z670 70),Z4116,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1590 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3434⟩,⟨Z931,(R u100 Z1839 100),(R u100 Z2681 100),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,(R u6 Z1909 6),(R u117 Z2745 117)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3917,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1196 120),Z2126,(R u57 Z2923 57)⟩,⟨⟨(R Z549 u44 44),Z4011,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1490,Z2361,(R u120 Z3301 120)⟩,⟨⟨(R u71 Z721 71),Z4155,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1682 65),(R Z2566 u58 58),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1051 u69 69) u81 81),Z1952,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z409 65),Z3939,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R u90 Z1321 90) u122 122),Z2170,Z3098⟩,⟨⟨(R Z601 u5 5),Z4034,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1537 32),(R u48 Z2387 48),Z3341⟩,⟨(R (R Z791 u96 96) u112 112),(R u100 Z1733 100),Z2606,Z3602⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3864,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u71 Z1997 71),(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨Z460,Z3961,Z460,Z460⟩,(R u90 Z1404 90),(R Z2221 u123 123),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1572,Z2424,Z3390⟩,⟨(R u90 Z889 90),Z1789,Z2647,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3886,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R u57 Z2074 57),(R u120 Z2886 120)⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,Z1452,(R Z2299 u46 46),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4122,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2497 57),Z3441⟩,⟨(R Z947 u81 81),(R u100 Z1848 100),(R u120 (R u100 Z2685 100) 120),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3784,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z994,(R u6 Z1921 6),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z368,Z3921,Z368,Z368⟩,(R u57 Z1231 57),(R (R Z2142 u46 46) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4015,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1506 u26 26),Z2372,Z3319⟩,⟨⟨(R u71 Z729 71),Z4166,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1698,Z2577,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1065 6),(R u7 Z1967 7),(R u120 Z2790 120)⟩,⟨⟨Z425,Z3943,Z425,Z425⟩,Z1339,(R (R Z2193 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z610,Z4041,Z610,Z610⟩,(R u32 Z1541 32),(R u48 Z2392 48),Z3359⟩,⟨(R u1 Z804 1),Z1760,(R Z2616 u59 59),Z3615⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3874,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),(R u71 Z2003 71),(R u120 Z2837 120)⟩,⟨⟨Z474,Z3967,Z474,Z474⟩,Z1411,Z2253,Z3199⟩,⟨⟨(R u6 Z644 6),Z4081,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1578,(R Z2430 u112 112),Z3417⟩,⟨Z902,(R u100 Z1828 100),Z2662,Z3666⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3898,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R u57 Z2081 57),(R u120 Z2896 120)⟩,⟨⟨Z510,Z3993,Z510,Z510⟩,Z1457,Z2304,Z3245⟩,⟨⟨(R u7 Z688 7),Z4129,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1640,(R u121 (R u117 Z2519 117) 121),Z3458⟩,⟨Z952,Z1852,(R u100 Z2689 100),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z976 u28 28),(R u117 Z1886 117),(R u117 Z2729 117)⟩,⟨⟨(R u71 Z313 71),Z3904,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u121 Z2100 121),(R u120 Z2903 120)⟩,⟨⟨Z521,Z3998,Z521,Z521⟩,(R Z1478 u125 125),Z2317,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4137,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u1 Z1653 1),Z2541,Z3510⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3810,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1003,(R u70 Z1941 70),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u1 Z382 1),Z3928,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u90 Z1307 90),Z2156,Z3052⟩,⟨⟨Z576,Z4023,Z576,Z576⟩,Z1517,(R Z2379 u112 112),Z3327⟩,⟨(R u32 Z745 32),(R Z1716 u36 36),(R Z2589 u122 122),Z3579⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3854,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1074 6),(R u7 Z1976 7),Z2796⟩,⟨⟨Z448,Z3950,Z448,Z448⟩,Z1354,Z2200,(R u57 Z3117 57)⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,Z1547,Z2398,Z3378⟩,⟨Z849,(R u100 Z1775 100),Z2639,Z3623⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3879,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R u120 Z2040 120),(R u117 Z2843 117)⟩,⟨⟨Z484,Z3976,Z484,Z484⟩,(R Z1426 u96 96),(R u100 Z2264 100),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4089,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1584 u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3427⟩,⟨Z913,(R u100 Z1835 100),(R u120 Z2678 120),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,Z981,(R u117 Z1895 117),(R u117 Z2738 117)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1174 32),(R u121 Z2107 121),(R u120 Z2909 120)⟩,⟨⟨Z526,Z4004,Z526,Z526⟩,(R u32 Z1483 32),(R Z2327 u125 125),Z3291⟩,⟨⟨(R u7 Z706 7),Z4150,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u65 Z1676 65),(R Z2562 u58 58),Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u117 Z1034 117),(R u70 Z1949 70),(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R Z2167 u122 122),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z580,Z4030,Z580,Z580⟩,Z1534,(R u48 Z2384 48),Z3335⟩,⟨(R u48 (R u32 Z758 32) 48),Z1725,Z2594,Z3596⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3861,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),(R u71 Z1991 71),Z2824⟩,⟨⟨Z454,Z3958,Z454,Z454⟩,(R (R Z1372 u89 89) u123 123),(R Z2217 u123 123),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4070,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1553,Z2420,Z3385⟩,⟨(R u90 Z882 90),Z1783,(R Z2644 u123 123),Z3641⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3883,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),(R u57 Z2067 57),(R u117 Z2847 117)⟩,⟨⟨Z496,Z3980,Z496,Z496⟩,Z1449,Z2276,Z3226⟩,⟨⟨(R u70 Z673 70),Z4117,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1595 32),Z2488,Z3436⟩,⟨Z933,(R u100 Z1841 100),Z2682,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u6 Z1912 6),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3918,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 Z1202 120),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4012,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1491,Z2362,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u71 Z723 71),Z4156,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1684 65),(R Z2567 u58 58),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,Z1958,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z412 65),Z3940,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1322,Z2185,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4037,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1538 32),(R u48 Z2388 48),Z3351⟩,⟨(R u1 Z795 1),Z1736,Z2607,Z3610⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),(R u71 Z1999 71),(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u90 Z463 90),Z3962,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u90 Z1405 90),(R Z2222 u123 123),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u6 Z635 6),Z4076,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1573,Z2425,Z3412⟩,⟨(R Z894 u81 81),Z1798,Z2649,Z3661⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3895,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R u57 Z2076 57),(R u120 Z2890 120)⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,Z1453,(R Z2300 u46 46),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4123,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2502 57),Z3443⟩,⟨Z949,(R u100 Z1849 100),(R u120 Z2686 120),Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3786,Z35,Z35⟩,Z998,(R u6 Z1924 6),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3922,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1232 57),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z562,Z4017,Z562,Z562⟩,(R u90 Z1512 90),Z2374,Z3320⟩,⟨⟨(R u71 Z730 71),Z4167,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1699,Z2579,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R u7 Z1968 7),(R u120 Z2791 120)⟩,⟨⟨Z428,Z3944,Z428,Z428⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨Z612,Z4042,Z612,Z612⟩,(R u32 Z1543 32),Z2393,Z3372⟩,⟨(R u1 Z806 1),Z1763,(R Z2618 u59 59),Z3616⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3875,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),(R u71 Z2004 71),(R u120 Z2838 120)⟩,⟨⟨Z477,Z3968,Z477,Z477⟩,(R u90 Z1415 90),(R u100 Z2257 100),Z3200⟩,⟨⟨(R u6 Z647 6),Z4083,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1579,(R Z2431 u112 112),Z3420⟩,⟨Z905,(R u100 Z1830 100),(R u120 Z2674 120),Z3670⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),(R u57 Z2083 57),(R u120 Z2897 120)⟩,⟨⟨Z512,Z3994,Z512,Z512⟩,Z1462,Z2306,Z3246⟩,⟨⟨(R u7 Z691 7),Z4130,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1644 1),(R u121 Z2522 121),Z3477⟩,⟨Z957,(R (R Z1875 u5 5) u53 53),(R u120 (R u100 Z2690 100) 120),Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
