import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2467552 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 17047027752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1581121) (lf 51133398294557)) (node (node (lf 1319057) (lf 3424567) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 17047437402) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 1892455)) (node (node (lf 119307280507029) (lf 3424613) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834773) (lf 5436448843) (lf 139104127639757)) (node (node (lf 4228112411) (lf 11275395112) (lf 4228112411) (lf 4228112411)) (lf 103366643761306) (lf 1531274456545771588) (lf 2089191))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 116560715481146) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744801) (lf 995415378645057692)) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 16644964464) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 17044376608787) (lf 3457393) (lf 17044376608787) (lf 17044376608787)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 132507192090855)) (node (node (lf 1318945) (lf 16107044871) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 52232641470535) (lf 208915598770236))) (node (node (node (lf 79790579942186610048679940) (lf 3277083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289417) (lf 15705047104) (lf 128104984289417) (lf 128104984289417)) (lf 6644342851) (lf 1144036915261587614)) (node (node (lf 117108525670547) (lf 3539273) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 128107132035271) (lf 9150666052579048063176)) (node (node (lf 120409073901723) (lf 3441021) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 14966972619) (lf 9372022478413690945710)) (node (node (lf 2617548835) (lf 1916945) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 136903762043081) (lf 17114718431))) (node (node (node (lf 647199) (lf 3195179) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 15705210964) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 59930162520133)) (node (node (lf 87421443301523) (lf 3490135) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 1663051) (lf 62129722662989)) (node (node (lf 10537361557) (lf 14362001413) (lf 10537361557) (lf 10537361557)) (lf 1116994424494424216) (lf 132505178579145) (lf 141303419314385)) (node (node (lf 55528357437477) (lf 131951596797976) (lf 55528357437477) (lf 55528357437477)) (lf 4362592287) (lf 122610379350219) (lf 1157564758855909568)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 2751782947) (lf 116560312827956) (lf 2751782947) (lf 2751782947)) (lf 35738356162593) (lf 8389369933)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 16644866148) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 1612349146651181126)) (node (node (lf 119309428007063) (lf 3359079) (lf 119309428007063) (lf 119309428007063)) (lf 33538661720085) (lf 6241755205) (lf 132507057823917)) (node (node (lf 6375858207) (lf 12886007872) (lf 6375858207) (lf 6375858207)) (lf 35738222026797) (lf 1531274456545656852) (lf 17249018089))) (node (node (node (lf 1613957) (lf 3195157) (lf 1613957) (lf 1613957)) (node (lf 10920724715757726105608) (lf 126456320278586) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197728417) (lf 1826911)) (node (node (lf 46731190509587) (lf 3490115) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 2081016) (lf 11879702699) (lf 11879702699)) (lf 8486466157489704943750) (lf 136904835915945)) (node (node (lf 50031738707987) (lf 3391859) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103820822) (lf 7449747535) (lf 132507192058063)) (node (node (lf 2214830105) (lf 16912449543) (lf 2214830105) (lf 2214830105)) (lf 95509714830349899919622172) (lf 1540282755446358086) (lf 141304224653501))) (node (node (node (lf 6198790635083801870468) (lf 3326241) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 116561655005256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 6241787937)) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446957) (lf 114912455598217) (lf 9150666052579047833768)) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 16040845519) (lf 62129722499121)) (node (node (lf 87650737709102135901454371) (lf 2080785) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 119311307448473) (lf 1153061708313116862))) (node (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 17047388244) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 1603340847750594596)) (node (node (lf 963853893275631750) (lf 3440987) (lf 963853893275631750) (lf 963853893275631750)) (lf 8855301943827497320592) (lf 113813212455107) (lf 68726792429645)) (node (node (lf 12684894365) (lf 15435874309) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 88255274378863047984037892) (lf 102265856147496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405487) (lf 122060556427466) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 126455917625396) (lf 56628003266595) (lf 56628003266595)) (lf 11806208975238511067168) (lf 121510733455565)) (node (node (lf 3422740499) (lf 3178813) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 16040927463)) (node (node (lf 119309428007061) (lf 3506535) (lf 119309428007061) (lf 119309428007061)) (lf 11363464594523139899412) (lf 14832738507) (lf 139104127590573)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 121510330671253) (lf 16712016057))) (node (node (node (lf 319495) (lf 3375385) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 6376054863)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 44535120437257) (lf 132506789388457)) (node (node (lf 87421711769747) (lf 3539315) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 6375989319) (lf 131407411994831)) (node (node (lf 106113677910173) (lf 10201735192) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 12617996332616565440534) (lf 140754468831420))) (node (node (node (lf 630829) (lf 3309861) (lf 630829) (lf 630829)) (node (lf 1342097980676988962) (lf 126457259802696) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1613893) (lf 193520355377184)) (node (node (lf 7822230220957683957892) (lf 3424597) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318524526761) (lf 128107668971721) (lf 131407411765419)) (node (node (lf 2214830101) (lf 10201636888) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 62127843434569) (lf 1657386792527724592)) (node (node (lf 93469629776035) (lf 102264782405656) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 977398781112287384) (lf 141304358904001))) (node (node (node (lf 1695903) (lf 3375413) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 15705227350) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 130307766132901)) (node (node (lf 18143619768341) (lf 3408225) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 129207314784459) (lf 13429788191944442740780)) (node (node (lf 14832607389) (lf 2031621) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 99517413499043) (lf 117659019165736) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 122060489179290) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3162383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 138550545711156) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421857) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3375425) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 16108044400) (lf 3288719403) (lf 3288719403)) (lf 113812943986883) (lf 132506789404901)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524836) (lf 15906513101) (lf 9298240007367613317292)) (node (node (lf 12819095703) (lf 15435874311) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 118761551593620) (lf 141303956054201))) (node (node (node (lf 1368199) (lf 3522841) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 117660629778496) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 122610245099679)) (node (node (lf 86321931657363) (lf 3408201) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 1477220814650114056) (lf 136905372803273)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (lf 4362543145) (lf 14027448519) (lf 9372026984762366017742)) (node (node (lf 864779649745649808) (lf 14362001425) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100906021037) (lf 999917878962077846) (lf 17249067231))) (node (node (node (lf 1679517) (lf 3424553) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 117661971955796) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 5838675991) (lf 3359063) (lf 5838675991) (lf 5838675991)) (lf 132503030849705) (lf 8560226109437932765320) (lf 129758144315562)) (node (node (lf 6241361941) (lf 12885426181) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 7583965257) (lf 141303419347177)) (node (node (lf 29140078338083) (lf 117657945423896) (lf 29140078338083) (lf 29140078338083)) (lf 4362592315) (lf 12765570287955625001034) (lf 141303956250817))) (node (node (node (lf 270353) (lf 3506485) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 125358956118106) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 129757943210148)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 417811) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 2214846487) (lf 2080901) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 6107586579) (lf 203416228479026)) (node (node (lf 125905692598437) (lf 15704850472) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287689390) (lf 8389369947) (lf 3449251))))) (node (node (node (node (node (lf 548899) (lf 3178761) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 102266661453876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356260913) (lf 6241820749)) (node (node (lf 1450129) (lf 3473719) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 126459138850916) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 61029808365639)) (node (node (lf 119307817394327) (lf 3457381) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286629) (lf 5167996997) (lf 139104127639725)) (node (node (lf 6375596059) (lf 12080701492) (lf 6375596059) (lf 6375596059)) (lf 104466155389082) (lf 1531274456545771540) (lf 2089175))) (node (node (node (lf 1122437) (lf 3424531) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (lf 141300197728441) (lf 1135028616763703452)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 138554572243056) (lf 4228243495) (lf 4228243495)) (lf 8486430125394151096454) (lf 132506789404873)) (node (node (lf 32437539397651) (lf 3482023) (lf 32437539397651) (lf 32437539397651)) (lf 3825623063) (lf 1695823) (lf 140203907735787)) (node (node (lf 2214846493) (lf 16107233392) (lf 2214846493) (lf 2214846493)) (lf 68723570810925) (lf 52232641470487) (lf 208915598639164))) (node (node (node (lf 79791760533807327459983364) (lf 3490077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160329) (lf 131954281152576) (lf 128105521160329) (lf 128105521160329)) (lf 6644359235) (lf 6376104017)) (node (node (lf 117110136283283) (lf 3162443) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 128107668906183) (lf 9150666052579048063144)) (node (node (lf 120409073868947) (lf 3473789) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 16040714443) (lf 1974385)) (node (node (lf 2885984291) (lf 2031633) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 119311441666201) (lf 17114718399))) (node (node (node (lf 9961593105864873607174) (lf 3244331) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 131955623329876) (lf 129205167055019) (lf 129205167055019)) (lf 97926090784102505085681668) (lf 59930162520101)) (node (node (lf 118208171548823) (lf 3539287) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 50032947060803) (lf 62129722662957)) (node (node (lf 12684861595) (lf 14362386518) (lf 12684861595) (lf 12684861595)) (lf 1116998273120665752) (lf 941365585509941392) (lf 141303419314353)) (node (node (lf 55528894308389) (lf 16644243480) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 122610379350171) (lf 1157563659344281792)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 117659824472116) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779568176) (lf 8389369885)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 138553766936676) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 1612349146651181094)) (node (node (lf 101715631349909) (lf 3408231) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782372) (lf 7315497029) (lf 139104396091597)) (node (node (lf 10805829787) (lf 13422362631) (lf 10805829787) (lf 10805829787)) (lf 35738222026781) (lf 121510599237829) (lf 17249018073))) (node (node (node (lf 1105927) (lf 3227925) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145800) (lf 15704997946) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197630113) (lf 6376087639)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 17047715964) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 128108608430249)) (node (node (lf 10404224882845128286226) (lf 3424627) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396146674166186006) (lf 5302214727) (lf 140203907735759)) (node (node (lf 4362346525) (lf 16912539772) (lf 4362346525) (lf 4362346525)) (lf 106115557187765) (lf 1540282755446358038) (lf 141304224522429))) (node (node (node (lf 7379382255801213173892) (lf 3391779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 117661166649416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 193520355475536)) (node (node (lf 117110136348821) (lf 3211601) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 128107668906181) (lf 9150666052578913616040)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 8781650092566125297862) (lf 1657386792662171728)) (node (node (lf 11208532131) (lf 2080913) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 136903762026649) (lf 141304359002361))) (node (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 119861129461846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111478853827) (lf 1603336999258325028)) (node (node (lf 963857191877664902) (lf 3490139) (lf 963857191877664902) (lf 963857191877664902)) (lf 8855301943827497287824) (lf 120410416455883) (lf 68726792429613)) (node (node (lf 14832378013) (lf 15436128358) (lf 14832378013) (lf 14832378013)) (lf 94902964506261946789871642) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 122060556427418) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 15704948788) (lf 6912532515) (lf 6912532515)) (lf 11806208974138999439392) (lf 139103053766869)) (node (node (lf 3422773267) (lf 3277117) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 16644882534) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 16040911015)) (node (node (lf 6789122479188201341064) (lf 3539303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608667668) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 120960776315076) (lf 16711884985))) (node (node (node (lf 581639) (lf 3408153) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 17047175226) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 6376054815)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 1477224663142154308) (lf 136904835899593)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 4362543157) (lf 7449731143) (lf 131407411994799)) (node (node (lf 106113677910169) (lf 12080783412) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 14967054551) (lf 140754468700348))) (node (node (node (lf 9887797121271134814212) (lf 3326245) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1342104577880981547) (lf 15705112648) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 46734143692867) (lf 193520221159456)) (node (node (lf 1237015) (lf 3473749) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 119311039013001) (lf 130857723322570)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 7583965263) (lf 141303419363561)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 1117012018962530456) (lf 141304224751857))) (node (node (node (lf 1695919) (lf 3391797) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 131955757547606) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 18143619768329) (lf 3440993) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 120410416439491) (lf 132507057873125)) (node (node (lf 8117414157133615939732) (lf 2031749) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 5839151171) (lf 811091)) (node (node (lf 125905692565667) (lf 119858042454056) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 1810525) (lf 3293443)))) (node (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 17047126068) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 139103053717709)) (node (node (lf 10403094675) (lf 3408193) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 2031850) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 136904835916005)) (node (node (lf 7969822190145161576584) (lf 3375473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524820) (lf 14832738501) (lf 1957999)) (node (node (lf 14966579351) (lf 15436144742) (lf 14966579351) (lf 14966579351)) (lf 35738221977629) (lf 120960574849172) (lf 1153058409375531192))) (node (node (node (lf 1630343) (lf 3162395) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 119859653066816) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 1477224663142154248) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3375485) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 14966989007) (lf 9372026984762366017710)) (node (node (lf 864779649745617040) (lf 14630469649) (lf 864779649745617040) (lf 864779649745617040)) (lf 139100906021021) (lf 119311441764553) (lf 17249067199))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 119860995244116) (lf 129204227498147) (lf 129204227498147)) (lf 46734412161093) (lf 6913024067)) (node (node (lf 5838659603) (lf 3408215) (lf 5838659603) (lf 5838659603)) (lf 132504104607919) (lf 8560262138234951729288) (lf 130857655943338)) (node (node (lf 6241624093) (lf 12885991488) (lf 6241624093) (lf 6241624093)) (lf 864792845361676440) (lf 101553901283135817486237712) (lf 132507057856689)) (node (node (lf 55528357404707) (lf 119856968712216) (lf 55528357404707) (lf 55528357404707)) (lf 35738356244527) (lf 104575551798932480008470554) (lf 1157564759124410608))) (node (node (node (lf 401425) (lf 3522869) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 126458467762266) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 10330428900450345598984) (lf 3539297) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959840803) (lf 981897982156300482) (lf 139104127639781)) (node (node (lf 4228128799) (lf 1105937) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 1744981) (lf 2089209)) (node (node (lf 125906229469349) (lf 131952670539816) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287689374) (lf 6241869853) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260897) (lf 8389369941)) (node (node (lf 1712273) (lf 3506487) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 15705342052) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 61029808365607)) (node (node (lf 101715094462601) (lf 3506533) (lf 101715094462601) (lf 101715094462601)) (lf 33538930286613) (lf 5436448837) (lf 139104396091621)) (node (node (lf 4228112407) (lf 12483354682) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 1531270608053633044) (lf 1892567))) (node (node (node (lf 1220741) (lf 3522835) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 119859250413626) (lf 26940786647049) (lf 26940786647049)) (lf 106115557105825) (lf 1135028616763637916)) (node (node (lf 46730922074131) (lf 3424579) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 17047617648) (lf 7449468967) (lf 7449468967)) (lf 8486466154191170060422) (lf 132506789404841)) (node (node (lf 50031738724379) (lf 3506545) (lf 50031738724379) (lf 50031738724379)) (lf 3825524759) (lf 5436465227) (lf 132507192090831)) (node (node (lf 4362346527) (lf 2031623) (lf 4362346527) (lf 4362346527)) (lf 68723570810909) (lf 47834326425623) (lf 1711436585126035516))) (node (node (node (lf 79791760605864921497911300) (lf 3178785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 16644571200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 6376103969)) (node (node (lf 99516339658901) (lf 3195211) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 119311039013061) (lf 8855486620552901755048)) (node (node (lf 837756402579759250) (lf 3506557) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 14966972615) (lf 62129856946257)) (node (node (lf 3422855203) (lf 2031761) (lf 3422855203) (lf 3422855203)) (lf 139101174472861) (lf 136903762043033) (lf 17114587327))) (node (node (node (lf 1302673) (lf 3260715) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 16644735060) (lf 129205167022243) (lf 129205167022243)) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (lf 7084346957107568115856) (lf 1486230763086635074) (lf 68727060930637)) (node (node (lf 14832345243) (lf 15301640197) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 1080978823360118928) (lf 141303419117745)) (node (node (lf 55528894341157) (lf 17046896664) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 121510733373595) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 119858847760436) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779568160) (lf 68725718556749)) (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 17047519332) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 1612345298024710182)) (node (node (lf 119307817394325) (lf 3424615) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608782356) (lf 14027432139) (lf 139104396091565)) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 121510599237781) (lf 17249018041))) (node (node (node (lf 73735) (lf 3277077) (lf 73735) (lf 73735)) (node (lf 10920724719606218129416) (lf 131953878499386) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7121298999747529801888) (lf 6376087631)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 44535120453701) (lf 136905372803301)) (node (node (lf 10404368998033204142098) (lf 3473779) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103722518) (lf 6375989323) (lf 140203907735727)) (node (node (lf 4362346521) (lf 2080775) (lf 4362346521) (lf 4362346521)) (lf 106115557187757) (lf 1540278906820018198) (lf 139104127525053))) (node (node (node (lf 7379454313395251101828) (lf 3178789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 119860189937736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 1585318752055590944)) (node (node (lf 6641530511650192507012) (lf 3375445) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91880723694654925561987088) (lf 119310502109321) (lf 131407546245323)) (node (node (lf 2214830107) (lf 1089553) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 1712209) (lf 1657386792662171696)) (node (node (lf 11476967587) (lf 92369177608216) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 136903761928345) (lf 141304359002353))) (node (node (node (lf 1695879) (lf 3244337) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 125358687682646) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907571876035) (lf 1603340847750348836)) (node (node (lf 963857191810515078) (lf 3318163) (lf 963857191810515078) (lf 963857191810515078)) (lf 434227) (lf 129206509478091) (lf 13429734148748914294828)) (node (node (lf 12684861589) (lf 1917061) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 5704933443) (lf 9445818464107209818288)) (node (node (lf 99517145063587) (lf 109962437656616) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 999920078253801626) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 131953475846196) (lf 6912598055) (lf 6912598055)) (lf 106115691421881) (lf 121510733455517)) (node (node (lf 5570256915) (lf 3277119) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 138553901154406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 15503777959)) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 990910679573102740) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3424537) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 109964048269376) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933327044768) (lf 52232909938767)) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 12101424440460528091144) (lf 136904835899561)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 7449862223) (lf 140203773485263)) (node (node (lf 106113677893785) (lf 12885426193) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 14564384919) (lf 139104060407996))) (node (node (node (lf 1417361) (lf 3375401) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 16644636744) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3490133) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 8560262142083443769540) (lf 130857723322538)) (node (node (lf 6241394717) (lf 12080685108) (lf 6241394717) (lf 6241394717)) (lf 136902151184553) (lf 5436448841) (lf 132507192074417)) (node (node (lf 29139809902627) (lf 109961363914776) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 1117012018962432152) (lf 141304224751809))) (node (node (node (lf 927837191354318982) (lf 3424565) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 16644751446) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 130307497435301)) (node (node (lf 18143619751945) (lf 3473761) (lf 18143619751945) (lf 18143619751945)) (lf 483379) (lf 129206509461699) (lf 139104396091627)) (node (node (lf 1302559) (lf 16912523388) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 5839151123) (lf 811059)) (node (node (lf 125906229436579) (lf 125355600674856) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 6241869909) (lf 3326211)))) (node (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 105565599039546) (lf 127005338427555) (lf 127005338427555)) (lf 106115691323553) (lf 139103053717661)) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 16913350780) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 128108608659657)) (node (node (lf 7969822190145161560200) (lf 3408241) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217803412) (lf 15906480325) (lf 62129856897103)) (node (node (lf 14966841503) (lf 1916935) (lf 14966841503) (lf 14966841503)) (lf 68723839311925) (lf 990910679573102740) (lf 2072701))) (node (node (node (lf 1122313) (lf 3195163) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 125357211287616) (lf 128104447385737) (lf 128104447385737)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 1477224663142137864) (lf 132506789159081)) (node (node (lf 102815008776339) (lf 3391869) (lf 102815008776339) (lf 102815008776339)) (lf 3825541145) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 864779649611399312) (lf 15301640209) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115557138605) (lf 136903762043093) (lf 141304358887647))) (node (node (node (lf 918828892453732484) (lf 3522857) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 125358553464916) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 5838725143) (lf 3424599) (lf 5838725143) (lf 5838725143)) (lf 106114751766697) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 85837127663781805736280084) (lf 13422362629) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998273120764072) (lf 114912858317001) (lf 141303419347153)) (node (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 12765570287955625000986) (lf 1157564759124410560))) (node (node (node (lf 663569) (lf 3359031) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 16644784218) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 129757741613220)) (node (node (lf 10330428900450345582600) (lf 3375461) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959840787) (lf 1053955576194228418) (lf 130307900350669)) (node (node (lf 6375612447) (lf 1187975) (lf 6375612447) (lf 6375612447)) (lf 104466222637210) (lf 46734814781461) (lf 2040039)) (node (node (lf 125906229502117) (lf 16644374568) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287591070) (lf 51133398294605) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (lf 35738356228129) (lf 6241820701)) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 131956697071716) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 61029808136231)) (node (node (lf 119307280507017) (lf 3539301) (lf 119307280507017) (lf 119307280507017)) (lf 31339638464533) (lf 6241787981) (lf 132507057823949)) (node (node (lf 6375596055) (lf 12885426183) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 12544200348022960848916) (lf 139654621610198))) (node (node (node (lf 1351813) (lf 3178773) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145828) (lf 125356808634426) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197728433) (lf 1135028616360984732)) (node (node (lf 29139004465171) (lf 3457347) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 16913465468) (lf 7449600047) (lf 7449600047)) (lf 8486466157489772093574) (lf 136904835915977)) (node (node (lf 50031738740763) (lf 3359091) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973103820838) (lf 5436465223) (lf 132507192090799)) (node (node (lf 35736342732825) (lf 2031751) (lf 35736342732825) (lf 35736342732825)) (lf 95507501207548606221221916) (lf 52232641372183) (lf 141304224653533))) (node (node (node (lf 110512261243017) (lf 3277089) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 17047224384) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97322144410151951708749891) (lf 6376005665)) (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 128107132035269) (lf 9150634525732254580904)) (node (node (lf 981871590655615122) (lf 3539325) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 16040714439) (lf 62129856946225)) (node (node (lf 6644080675) (lf 16912449553) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 136903762026697) (lf 140203773386943))) (node (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 138552693194836) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681115943859833552900) (lf 1603340847750594628)) (node (node (lf 711652314142883974) (lf 3391835) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855234388183685070992) (lf 1486237360290627659) (lf 68727060930605)) (node (node (lf 10805813397) (lf 15301910628) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 1080978823225868432) (lf 9445818464107210014928)) (node (node (lf 88253503491431971867082756) (lf 98967321215016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732417495893935505438) (lf 122610245001371) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 125356405981236) (lf 6912548903) (lf 6912548903)) (lf 11806208975238779502624) (lf 68725718556701)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 15705358438) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 1612349146650951718)) (node (node (lf 101715094446217) (lf 3457383) (lf 101715094446217) (lf 101715094446217)) (lf 11363446580124630417428) (lf 13758980293) (lf 139104127590605)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 119311307415701) (lf 16712016089))) (node (node (node (lf 188423) (lf 3227927) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 16644522042) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 6376087583)) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 40136939708425) (lf 132506789388489)) (node (node (lf 10404369013426501156891) (lf 3506547) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1396149972701069334) (lf 7449731147) (lf 140203773485287)) (node (node (lf 87045020344130017658339344) (lf 2080903) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 1540282755446259734) (lf 140754468831452))) (node (node (node (lf 630801) (lf 3227941) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 193520355475488)) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494582086001678942224) (lf 128106595131529) (lf 130307900137643)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 5436465225) (lf 1657386792661942320)) (node (node (lf 11476983971) (lf 98966247473176) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 1117012018962530504) (lf 141304359002305))) (node (node (node (lf 1433759) (lf 3309873) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 130307766132933)) (node (node (lf 1253401) (lf 3375457) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 129206375243971) (lf 13429788193594314162220)) (node (node (lf 14832345237) (lf 16107217008) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 125905424130211) (lf 116559507521576) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117039) (lf 120960977551514) (lf 3260675)))) (node (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 16644472884) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421873) (lf 139103053766861)) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 17047535718) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 1071984270166769830)) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 14966579355) (lf 15301927012) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 120960776315028) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3490073) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 116561118134336) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 140202699612375)) (node (node (lf 83418980732527781374738436) (lf 3375433) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 12101424440460528091144) (lf 128108474212521)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (lf 3825639449) (lf 14027448523) (lf 140203773485231)) (node (node (lf 725166411895472272) (lf 13422362641) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021045) (lf 14430036119) (lf 17249067247))) (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 17047289928) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 6778806339)) (node (node (lf 47830836387863) (lf 3539285) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 7969930299079227113608) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 12483338298) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 7583965261) (lf 141303419363537)) (node (node (lf 55528088969251) (lf 116558433779736) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 1794139) (lf 141304224686273))) (node (node (node (lf 139273) (lf 3473717) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 17047404630) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 129757943210180)) (node (node (lf 10330428900450345598996) (lf 3490145) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 417827) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 2214846491) (lf 2080773) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 6107586627) (lf 679987)) (node (node (lf 99517413531813) (lf 126455112319016) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299262110) (lf 6241869901) (lf 3416479)))) (node (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 1035923583082487942) (lf 109963645616186) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197744817) (lf 1135028616763703500)) (node (node (lf 84672462880915) (lf 3473729) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 2081002) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 128108608659625)) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 15906611405) (lf 62129856897071)) (node (node (lf 8191210140627843104918) (lf 1917063) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311917) (lf 1761367) (lf 208915598770268))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521225897) (lf 126456722931776) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 1004422578034032798)) (node (node (lf 99516339626131) (lf 3490121) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 120407194820755) (lf 3416479) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 13893198023) (lf 9372026984762097385646)) (node (node (lf 1335331) (lf 15435874321) (lf 1335331) (lf 1335331)) (lf 106115557138589) (lf 119311441764505) (lf 141304358756543))) (node (node (node (lf 385055) (lf 3162411) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 126458065109076) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 1876069)) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833321) (lf 8560262142083443753096) (lf 68727060930661)) (node (node (lf 10805813403) (lf 14228168788) (lf 10805813403) (lf 10805813403)) (lf 1116998273120764056) (lf 132505178595529) (lf 141303419347121)) (node (node (lf 29140078370853) (lf 15704719384) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 12765561280206010400794) (lf 1157564759124345024))) (node (node (node (lf 1187977) (lf 3408183) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 88520954929301) (lf 3391845) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 1679437) (lf 130307900350637)) (node (node (lf 2080595991) (lf 10201653272) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 51132995510293) (lf 2040023)) (node (node (lf 6641602578041397330052) (lf 138549740404776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196232862) (lf 68725718605909) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2467552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ac6114c6f8d5e2dc2593c1fb0d3e19ea46ac8d5164e0c32636c49116d131ae56488cc98d30e143d84c678d3e19da632c32915f60c9a40ec81d00c5230e49b88c309c92376479893511ba3022631c70517f531862b8862b1811317e38d876c98bb194c47bc8f911ed2ff600a814317f9316e36f866696ef15c460448d996ee0c2a400c8d9100224ec3d1406580ca1dec4e24c598dba19e262bc3930f4531563e086d298a730641be4c2f973223ba57fc909100224ec3cf493d841e0caa3fbc7f7127a1e7a033c77904522bfc4934065985e019c032864098a319545f34c4f8f46078c626c94710f60c2a625c9491235312639f86d2988f032408e4c4590ba08b2621c64f0f46310659e88f0987f0bb41854c37814230da61ec85911e530ee061831e98730d740648362986f11442cc4c3583c62c22619c69b0e7d30c636e8666985f1dfc4e24c2d81620c3a615c20f0d1530a62ac864a984f200449382ed0ef12cde10787790d162cdc4944881926a2202486c935121930960f1830b163e2c2a611c4910ab216a446c880111de192a610c8e1183f23e44424c1d8222042404f4ba791b624fc49448cf974e233a60dc5690922117c2d48add0b0130661c287a28ffb1ff446a8bfe97372e6c5ff4c1783c62c6a60ac20f18270b2c1154c1181b206b42d58c0f91b22004477864e95cf15a45734c0d835a193a605c569181303642d54c0785da0c32600cc0106193016165874c980715a42c04c01973221c25ffc5690b052ff627e85f097f71f343d848a18f9a1eba3ffc7ff11412fe60d680f697ef0bd419447f98ff224025fac5590e952fce2ac875097e312443464bef88ba199a5f6c5730fcd2fae06c8be987b20ca25f3c20f0d192f9607d887d90fa25244184be3834e02b407b47e992721fa240dc81b00c52f8606c85ac97bf09ec13a841297bb03641954b85970a12ca563c4910ab21d2c48d8949158d2f6e0d283e108212f66056830c969302c45a44bd7870e10325eac58d063d2036406805297a715a45e8c0b10b052f3e17987e695a72cb433347e78fce2b4a5e6c4910b512f2e4a28b2f0b052f261ce87a2978f02c41864bc5926e230a1e7c44b0a1e120a1e6c3cf00ae0f3259fc7d717862cc43858b3e97871ecc3d8861d16dd2cc61e28b309783146428a8676977f146c23e4bbd8a36120a5dcc3c30e1e1c445dc4bbb87861c343858bb995b201745dbc3c50f650f0e3d787b107862b625dac343007e03f25d9ca770b7a29a25d8c18d033210ca56cc61915b12ebe2a185370edd2eb6395855f0edd2eae1e0831a97530f642064b6182d6147c5b04ba78fee23c43274ba5842e092245ec92311792e8e36e867697430a3c02e49698d661a9c4b44b97972e25c25cfc39d16392e7649a88dc97372b742d44b99929223625cbc77b12ed2e56147831c97272c3c47e4b918d421ab44b44895903e246444a4b8f89221a224b0c96112e12d4e1a38b529683008400e8b40971b0eac18c4b8b868e0b8c216496181b225825c4c39306dd2e1e2ac8650970b24244a488b6970715c431585dc92d325a45b989649703233c49f88f092c31dfc4b04b7f8c9212f25bec3b70f692dee383805c96f30f043d9485d8ffe217242cc93510b12dde5b687a296eb2cb45854b738042007c58d4b7188f219da5b7c70b16c12db63fc887496d71fe44684b698caa1a225b3c6550d192d9647f885696c70adc03a489190e6226a1d4c891075121ce49f887291ff24fc47f4b618e1a017241bc8f9106d2d7e23c867a96bb11d42c94b5b90fa252444c483b926e20ea5acc19d07f92d5e2f983850f6520f649c883c96ab1b7c5844b5385c610d25a8c3b706f92d3e010801d16912d360fd86b70cf12d2e23d805c969315a42c2485b871a1e8a3fdc7fb10b52d1e3bc88711292249a5a2c46f0b252d0e388805c968318142c44b3f8c361eba59ec93f12792196010801d10c92cee564887096730fb455f4b378fee242a59ac4f90be121ee3ff887a96670d54171824a96630f0c02e4b2f8ffa2352596c5851207240c49188d296570c3c594c8d5164f23e443c4b2591722c8e49f88ce964319ac58fcaed10ed1fc63f8812c963b17e43d14b1b8caa19aa444c80111112c663e787ae962f1ff445f4b158df61ec2589c4950b5214d434446358ae218d424a85a890cb15ac2c247f190821fc4432825096230bbc1c9830a961f25244844b0d8a360172585c45f0cd52c2632a866895fb144457e4b078cf619e428e847c960b099436d4b038a2617ba580c68b044e242457fc94910a92bf628987ae95f7037406d8ab895f3220c57bc923121d2bd6050858295e70df4578c19d0bd52bbe0a185ea95db1fec4814aeb81b20ca2574c20f064d2b9e06c80b10b56160c56ecadd11b12b9628f86d295c71edc3d84ae18fee21cc1864adf8156160a56ec80111992b6e33e86770d6a07fa565c00503ca2b2a56cc61700b92b5e1dd8ac495ab1b5436d82930a26017240dc81b101f014c3f5c7eb101d2b4e3f2800495a313e436c4acf81662b360028acb80a61f9449b880c9593252443e4ac792121a22562c7030e020172561c4f7158318ec2f44abf87560df255ec6df15770e743d04ab98426085455bc00500c61fa449c881a956b206c0314ab38f3e1fe63fc89409563112c3694aaf81921662556c1fb0cf5) (ReplayFast.packedGroup 6 0x248e4b9892a923325e449448f992da249a476c955124523ae4a8891891cf25ac47c48e592ce23b244bc95311d508164ab88e68107253c4724035929a225a011c023006900ae4a5802a804f009c10240758552020a026c0230099012601180488097008c025404380ee010a020c0770081011603b8044808700b40214041805a0102022c02d008900460088074801f003c03a400d801a01d200cc9a3003124ce4c880189263263400c492f93120062496c9ab003124ae4d38018925326bc00c4927933e0062491c983003124664bf801891f3266c00c48ed932e0062475c9810031239e4c2801891cb25f400c489792f60062035c06b003101a60348018807700ec00c40398072006201ac035003100ae015801880db01b400c4037806e0062029c89700a5001644b80049093225c4244853912e214a405c8971015018e47680628fe723b43f9480991da2022409c91910251fd648c87f48fdf24643f748c79232231a3f6c9330fd9213e499884e905f24cc417482b926620aa403c933100d231649c88c490c324e44304829927220a242fc93710bd210e49a8842904324d44104097926a025a470c93f1251072649f81c8915324fc473488b927e222a412c9491049228e4a488e4902f228c40b488f9146223a41cc8a31071207e47c881e82bb23e40ae48a791f223aa452c8f911c1111e49184468ef324c43bc484b925e1de2421c92b0ef120964938778904724b43bc4447914e111a410c8a5088d207e45484468393212c0e4415d9086057204bc823012d205e412809680c720840314813903e018a029c81700a5204640880528feb204c02940058fea00123f9c7f300091fbe3f780048fdb1fb40024b938dbe307a5b0c65517252bee0178afa957300c455c408181022d825ddc7d717751f9600f87e497c70d045f14cd186b23372658c35919a1037e01780de859f01ec16741af80f206ba05bc01d016d0b3603d82cc83d3007c0f444978066125a232c02108c9118e010846288cf008423340438036010a020c01b0081156e03e855a808b006c02240b5803a02d2102c28304092efe3ea8cde977b0d2c5c6408381063482042c085196100a60148bbe8acf00a45de44a9807612a2252c03b0949129e01d84a6894700ec251448180521202026c0350099159604285668ac702142b140cd810a1592012c0250199033e01280ce81a3009406842e781060b9a172c08305c90bae04182ea837702040dd4049806a01220dec0810379012e01a804a836f02040db40e7806e039a075c03701d503a601b80e8843f00e410f40ed806e03b223ec02908f90ba604182e8837302040dc422180720882241c029090511fe014847e890b00a42424201804e0802101c027040507fe01381fe9987020466144fd8a1e13f21e7c029079d348e0f681f704d11f9632a865b0cba00140f487e5126e21320f3c77505ee079c3344d2185020ba268fc6fd0cf134760d683410819346e023811a9a3313dc2f44d1789ee1b6268ac4f70da5344e2a4853b0edd34463b4853d0ee1343e27b87310da5343627b854a9a170cdc5754d09808e0472683c6cf0bdd21d649a88749a0b057c2184d038dfa1b4c28786769a03065c1be4b618f622d843d94cff8dee1be402e4cfd958a1ec267dc25d06f5206640c806299f30a1c1344cf7892232f267ac60b074a1e8a153c2a7054a0c9a679c0ad074a0c3240ac05311da2052678c7730ccd33be2fc8a5a99db17a4289877099d71da428c876e99d30afc1264ce7832210d2672cb3d11b51fa63f480048fd70b3402987eb10d522be49988ae99c70a7414d832699c3028418648ad927222b266fc3b10f61337635f8cdb8b9a1e6a66cccd514c908160e6820499af011c0894cd58ef629a2669c48709b9334602385cd0235333e2fc879e999b0cac0e98207048d332e141837a912b084c32e868a87cf1c7438f8063112a0f9a664c4f10bd1331e132837a998b1dfc52c4cc38316057c0db4cbd997a1a22660c6df1975312e3a5890998962422487c9230e36243c3474cbf8ae2296a65ec7730b5932ee3a687a1167a24725bdc4770ced1c561c1837b02c62b52384c70916f51c4e389805b0e2922ce49b88b29973184c3d983fb8bd617a4149816315fa01721fcc3fb00de0fe2642c94111e6182c64287a2996f187430d805c996b18c432885270b5132ce18e831902da033a583cb07005219ea658c5190ac532be19c82f507b20c9a494c9290ef132b6256864a96c700e45b14cab85b21cb43b74ca98b7a165a64fc1e3193e30d2653c9a700e932963bd878314e9328e32a8a8e9943058c2f74819926e206264fcb1f061513f622584fc97271a245c98666993b00940b68b6e974f1de45d385a899370094014859a99330bbc1854c978b02240c3354b2588be12cc5928580992b0b2c3a84aff95fe1a22649c20f0d1d1ff605887fd1289323e36f8c8e99232dac2c048d1926a2342647c45f0b022ace55988d0991b1d2c3fbc7f71239322e4818666983f1e7c3fc8668920324d44804835926a20d245fcc1f117d32261768bc90666320a643c941117724d445d4c8582a6193a641c94111020ca2443c8a3110d32062ac81ad0ca531ee63d89c498ff16a43448c7d95ee237a63dc77b13952486491892098f3124463bc559096531d63c487b098e71df439f4c718ae2)) (q (ReplayFast.packedGroup 6 0x8244324da7816602ac40688110fce3696403820b008608a26d1cb150df61acc3d78679051e2b62104ca0104120cfc5db8a469b370e1c6cb42099b36280455489c9135a25dc2eb8bb7148e0e1c3bf8a77041232640e98457129a2a3222bc4571aee19e222bc6ad0d362a944618a9684130e1c177887110f221cc5648889165e226c194832706de363c206840b01b608240a682c508ae04b26d0c56914ed367e46a8bfe9b3b209447e86689b3735145dbc9cb12f22edc1e18ac5153d115e41f88410fda1fd430184569b330a7c15282268b13206455a880d1aea11842c444578ada115c2c04bb78c322eda6cbc0b11a3a3656448830c9b27096c36a4d918ad216aa6c7c387034a10326c6c5691085362e17783911b1302cc1864ca199422aa26c3c011001a00e26c2c30d029e0dba6c1c6ff0cf936062aa8d7f807e12f26bec6e10aae1d2a65cc1e30cd932864328aab06ca272c64d8a6887f71ecc1fd87ae916722d430b86191165326e30987b30f5e0a4c64d8cb919421bec387805d02c605b42f7859b1af7150427e4ca18c261ecc3d78293193632e4650816d00ba2bf42f7809b1311328614986131936165c2cd85c70a3a11fc02e844b194134d632d865d156d17f62fe8d3490cb35ac4324d79962a2a7a6bbc6fb153d35d63038603101d0e3e177838e8afb0c3c3b9857d0cd52cee59d894c9ae70d0c595c0b116562f426b8c69b0cf535be2bc87ec8ddf1bbc02989169adb078c61b4d6b8efe2aa261bc8ff10e619ac61b830e9ad308341058ab69acf19ec33b829103fd35965e08562871f0e3c6acc1df061534e654c855914a521964328d59155634e45544d639702160269ccd2f14ee29a42b48d39153e358637d87af0f6219dc28d8d5f82e218826aec0b11ab717d42c14d5990ca2aa45558d2f14ee2a042b889cb12f234e46abca9f0df619e43d787b1051e32da69cc6ad0d361acc5528a9714ae12442d48b9911de2a7c61486fb1a713556165833f0815354e1ab879a9a8f1ab433c49c585962fca432ca8d06ca21946a38aa892e725cc4e28d411535351e6978d4714ed3546078864e9a8f351c5404d4f816e1fbc4164d479a8e286a6a6c2f51085352e0948acc9a8f28046a38d4d155615c46a7861d18f625e46a58a9f196e253456288710f62228c14285d909c21b626a6c2ef0ae215ec6a88825109623bc43888a51a8635342d54d518be619546a7877d1529353e6a58a9f129a0cfc1c388730f5e226c37a840b05962a926a3c2ef0ae215ec6a38825109623bc43888a5114e350c2d58d4d03c615c42ee8367066a32626a6cb9703c60bbc2b885fb0bee0cd460480db19320c3c05b838f105620426a3caab1a8e21cc4a68d4b92f2272c54f8d41148d35262ac84ba9a8f196432b857111b623c42d485ab00662e5c0c28d431a8e192c293897913962a7c6a08a47129a0f6c4388ab511461fa404785dc9a8f17cc4bc89cb153e22d46a2c3d9148d350e03e80790ca1350645a861d0c3622ce5628b310f61219645988650ef628ba463c841118e1392432c8650ef629f43158a7490cb1dec5448a6514ea285c53e886513f9230e1658932895b119400288b0892f230c45544438886149c2c18581015612b428284969a7f0bd44704d3385de2382459ca331166286a295c6550cb214aa459c8b314d122d63d787b3078a2b12459c8b51519125e23288ab11661f9c32e8496916b2a045008d2f14ee21962b585f510ca236c47885a90b56192c3278b9702f20cd403e85270066078c2b58d3f0cae196445a88cd11ae228c43d85dd0bb2326409281290a0234ca45ac6590cae1954019858117fe117c05588b49a7f01f40f1856b05de210c425877911d22cbc43d85dd0bb22ffc4a68c99024a1404058838f035e34f63fa884690cb17d42b582ef164621cc45488e110ca16045ff894d0bba176432a86570cb2117c23080b3016202ac093852b0b522e64477864b0c9e14940d784e5118e211a295c0330a5622d624b8005116934ee3be8a6e9a7317cc3d74d378c0634d623085809a670e3c5664d318ae216aa4a6c387129934be53b862b150134b617a83269a57095c36b4d298bf229f2693c53b0a8a1372692c2650e2934862ab85531035337626284cb0ed5314606583bf0635307e06c85ae935f17e454049ab832206da4d3c70900ba11ec33e49a3856a0ae40e8499f99fe1b4a4cdc0730a821b6c49c8266932f15142a0844e9323066c075498d8a8a12a24c4c197028925be4b78a98930b27945008a570ab200fc25d4983951a28046288a969303152439f897f80de19024bec06d00d219024bdc7530eb21b4a03fcc210655013603f804c92eb0ce419d89cc92df1b7c542405580260ac41338055001925b606c89da92ab16640b7859280cb0194308895492d70b9c146896785021b524a9c01312a5258e1c986df12ae2db43d045a58b4a0caa4afc6d312721c624adc67d126b073449a495783c62c424aac5e10c2a24e402e49538186254618e831b051e08024a7c17910312536177833f03c60c2a4a5c3d90672102a4a4c473127f13e422749398da60a1c36d4937835a0d142094935850607fa499c2f507b20ce4107832716b6102a498c339041e08ac6048042925f078458441e785da079a00cc96f003124b64b189329257257c498492992b624ba493c9751259) (ReplayFast.packedGroup 6 0x89425e864717510e3e5548b1103a60e4c177830d01422d7c52b857b0fb22a942ac838f0b962ecc4f2862b007e12d462b8941117635fc6b844b585de33cc1c9830d014217cc304859b1afe22e459e8dd709690e3e715859918ae25044a288bb11ee35fc32989e503420d5c08e42c194021e747178a470fbe1d0c5008aa91622074c1c982ef061a2d7c52b857b071e197c4e489ad12ee0b042e58bb313ca33cc05181ad1c36182440a8dbf122a15cc24485a911b62cf437687a09c37372462b42c181420e4c50089c9135a25dc7158c571c0225144a385550a9e23dc3ff8e1b0c9e252c40781a505822ad2717caa90fb22a945548b1103a60e4c177830d01422d7c52b85590af627244d689771c0217cc304860b1c56172c5d9859b13ca35fc05188b71b7e2e6470e4e2b8be6165a5afc6b316bd115e500817f15562aa43ea87d3148e2a941c382cb1c5e28043ea8a470fa62a9416583871c5628043ea8a47067e0e1c64c81d308ad38ce2b48e318efe29da717ca8d1c562532716c8071021252e4a58a009c5721cc44d894a9c5337f42594e278c9605f43294e258aae142c3a54e23956211f2710c56b0b01387e127811f06e138762448e049c3706ac0ac864e9c3302842cd4e178b76164a06fc08901bd35fe22884791afe295a70ac655152d384e2df85969c23184c2cb4e0f8dca1d2a706cb3d10fd382e33c867d0d6611f25b6cb6d18ad38265b6830c9c0f11e42cc4e058ae616a2701c2c70dce1d32700cc571882192a690c07d1a4137fe48a86ec9bfb2e6445b4dfb8726315c67a87a10c121bac4064d9b8682366a6fcc5690b5137de2ac874e9beb1b4c3d385e89be7228c4774df186860e441c7880e9aab0e1c6aa4def8b8e37026eecddd0bd137b637986769bd719f46f4c9350db1379e49a86789bcb155c3254d7f8ab235fa6efc5fb1bbd378e327864b02f206bc2ab8d3c9bc30e1c68e4ddf824a17726eec1970bdd204e0d78813108d376e27086d29bb3058404d80249b9f0bbc1c38d1d06de3526445889a805b00cc0168d49131537362fa8a7c9b971bec3da4bd98df619f21c8c2ef07222f626cdc2ef1b3536d602084ba9b67093c36a417f82fe286a5bbc6eb125d26ce0608172927b17246e048ed8a1a158a271c38d035a1032104c9b3001a004400788ec82ff08240bf8a01066a28041c989af18ae24ec44482ef127a2a041b78125025236cc4a288f711462504440887519320e3c18681d5155236042718d510651138e4e489ad12ee02dc3bf8827105a29dc3f387f50ae2138c2ec493d94020cd45008db314d226bc62b8941173a220443a8a8105de0e4c186895701422a345548d81127a27943bf8b7714ed361652b8c29154936063bf8d2e99df2cf462b4c938c0a33ba5bfc80f1bb909ce0b5811c83031404325417f94020cd46da8a01139225dc2eb82ef04120e4c0c08d8516fe21c443d8ac91112251c1b7836d18ae1e8413986090fea2104194808f82fe023c0964b7f94d22aa46c289c912ee0bbc1c98c99071e0c344ab81d5151a12d44a0893b110222ec444836f06da2dfc6498dce96ff022c05b882710760ca40bf812c896b0e4c177830d014236144e489ad12ee315c2f986091952165c2cd8a770b96171c22889e514ae028c01f8dbf0ae6122425a838f102a219c64c81d505de0dbc1b68dcd1b6d06066da8a691402175c177820907262aa45bf8941127621d444088bb11123264186895701422a3449e89e51926372c1778875140232640ea838f139225dc0c0881506e2219c1504c938142074c5348c931766171c52b803f0aaa35c422884bc9ae312ec2488d71152d324e2cc845108f2360452b493d9402172c2cc8479009a0f6452383570efa046454b80d312792dfe5348a011552175c1c98c5719ea1e8430486dd1bae21dc43c8aed117a2bdc41b8b7f0dce1bac54f8aa5151a1ab433c877f0cee24d453b84790daa295c38d8721152e12446494b7f8be629a44e489ad12ee203c6ed89e516fe2ecc2e38a57007e37641f18ddd956a153c24684ba9bb306140bd80fa831306243188ab496ff17cc2cb85931bb202842288a57007e2dfa6edc9c9135a172c2c984511bb2295c1f2877f14ee0f8c55a848d0a9e12ca6ecc59308a237043be8a8d182e2a5a6ebc5f3139226b44bb82ef19320e3c18681d5102a02844338ca90b2e166c53b85cb0b8e11444f28a57014600fc6df857309120a840c08371096b223445d8b9d096a375632185a8830306046db42a1854209426e9c00f112d374600789229b9f20546e74d8585de0e4c6c24dcf9b6e219c6e6c05f04a1361667a8941127621d44448d849b9733d45b68cf29b93251447b864e9b8f070c13882509b8b153c3284961803a006c4b080f89b8713c42b14dc188f2164a6dfcc99071e36f60ea8acc9b7715d404785aa9b7311cc2c94db785de0e3c18687f5011621040964ce199c2165a6dac209140236ce19a860518ae250443a88d1139226b44bb82ef072632646c5838f061a255c55481d303aa02ac546877f14ee15a4601884308a2110433d87e70d6620346d8c45b14ad2b7e41d880c8adf15bc56f4daf95ee208a104c209143536b63d987b10e222b626d5c6af0ed108261048aaa9b5335d45e8856d8ada15bc3f44b7f96fe2ed20e7c1cf04cd328606d87e690cb215c11342099942))) (q (q (ReplayFast.packedGroup 6 0x201c407886d034e0b3c2094cf3952e195432f82ed139226b4500820f03c62c6c47e8907161e2b2442e89830d160cac1148491092a0a9c06e80d919e5369e17682ff0efa2a5c3c8878d0662369c5558e6d06b20d5c5008a47041e39941ce830b10ee21c43fd8af715920c9c1eb83d91466398c5468655193e1b7436f82270d162a9415f871b0ed1398e33d8d6703e624d41bd838307ab058c1ea4da785da1df454b877f14ee1e443c687930662398c500820f1cca369c5198e670dba39a46bc8a8d193e30d41c388fd148e2b241ab832b1ce703644f24e698dba083c17689cb12f20e141858c9f10e22a345648b43064e0f146a24e679402399454b820f05da1ec433b8385061621dc3fd8af7045239a44c14db1890e12447334da78f22398c5008e650efa2a5c10782ed05fe1dfc53b878d0662272c4e489ad12f225dc6d887b10f5e2efc33b838507720eec2f98a4706b62a341858ad9196e0174077887710f234bc53484ff0ff62cbc6018c1b044e2ffc22c82c51b4d36c67318a0105da1df454b8331139625e436e8db1070a0eec64f8b43151936c673187930f221df43bf8a770f1a272c4bc87b31b6229a44aa8cfd153d398e3be8a970efe29dc3c8878d0f260cc41aa83591cc6291a6d8c6dd0ad20bb417f8a97139625e45008e73151a19546d88c349ce719ec5a189351cd705941c04e6583a6078c7394e6385da0bfc4e5897913ca03647318e77146639e4419887f06520f5c7328a691cd603dc202830c9cf3279473182ff139625e45918873061a0e143d887b30be639e45e98a689cf3166465b8dd9050e0e0273bc2ed07b20e1c73ac32915c32b8443f4e738cf62a32736c79313ca398c3bf8a7701b20bb417f877d152e1e441988aab1cda21c47358ac914d20cac194859912aa083c1eb8dd914020d547378e71948e0f645194e6f86fa0e0c14283d49cdb0bb43c88331061e0c340e9839d0cf6291c546835503c62802735c56910e221e45cc88370b5a03e4734c487092200f4733c4db14ad39962cc85931bb232dc730c37d050a0e0a641c2ed0efa2a5c32a8793066227244d68c831cbe28041aa8359148e27941ce8e610cce1144731830d10ea250455e4e63814202c42cc8a689cc3241c576887b12860c343d280a1016217cc2cb8a689cbf0bb432a8c35193e083c47e839d161e2b24345832b07cf0c9c0c283e699071df454b8c8314360d2c1a78e5d948e280472dc38d1185320e17a877d152e1dfc53b83310726327c500835506b2291c4f283d9157a03646414cf986fa0e041598cf89cb307ec33c4e57980a23fc48e4e558742069c2094e538652390c1f088189ca3240443a86691c9f1dd41854e4d8a06118a725cdb10ccd39260fd86ff0dfa0c6418e816d00b92b2e0ee8aca9c8f196417888e09c8b0c345948582971b0d245c640e78326039a721c32905460caa720c573091216b271fc0a305e60c325a5c5970b3205c45a54e3d8d6e011c26d4e3b801e004401b4e398ad6177271bc2e10ed938d60e381e89c672e742d64c5983a63162717c83911c5386e32d88429bff20546ff4dfb9076023a6f8c93b114617626f3c88f128d375e597884a9b9f0b0c2054bc786822f1a6dfc4bf089211fa6dbcb290b0936c657688229aff078c1144d7180fa01ec3a74b438e1e2d0a6a8c45b096533d6019802f0b5933ce40c880300852ed623086e119712ea619f8a4496ff253453c417b82f6286a4c2c6890ee616a24abc3951296203430486e50f3d252e30583970f450e561ca89158dce1e82078cb9d11a236440788bfe908f23445ce88f717fe35446c844b598821e7a1a2c345035a104222bc20f1a590e3e32e820b0d150b066f386d4844b112c287847e82ff17ac6ec859a82f705fc5008457066a28045548393139225dc177817b151a258c0f18957154a21dc438887910f621cc3ec8aed111220dc47b89471136291c62b8cf50f4237ec41d885f058208944f242c18c0a29a42f985cb0b26114458d82518efa2a5a112c60514d225dc30489c90dd6203c4d681ad09c60f6c1ee8ab5044a2ecc2e386311b8a295a112c60514d21bac2fc85f31c56164c050845101ee023c33583710cb209420bdcaa90726089443b887110f221ec43988bd111220dc47b89471136315c67a87a10be6181453486dd139625e40bd89e50b9638ac2c980bd018e11cc23d891900ba07cc3c4867882f717cc3028a691bde295c3048393140227244d6897705de00fc1608bb302f6138c49b83db07ba0b145bf417b8be618145348def14ae280401f80ef148e05ec3ec8645154a03ec2d38984858317cc3028a691bde295c71582c101422a945da87d9035a291a0bdc60514d21b7430485f3139225dc52387d9154a1b9c3fa8815108e219c1c789e50b9638ac2c98dc1017a11cc52b89190ab206fc32881af00be05ec128836c871f0b043ca8d7f0ced0b066bf8592844b2aa41128a690c0a315c4a0839314022c440e98e3311a20bbc18680ab1b1627244d689770b02210c22884410cf636fc3598db0844b0b045008aa91622074c1c982ef16be295c026857b139226b44bb838f148e08942e58bb313ca18ac319863119e606b425a86090aaa315c6208652896b37c46db8ab507b6373a112cb1103a60e4c177830d01422d7c52b8a011c56166462b84511282251c45d87ff1296) (ReplayFast.packedGroup 6 0x2f5a74bc18d01d93a561ce80b10c0a3a526e2c6311b89235605888d517a53a56186887512822f22749c7d90d721e6a748c6050f3d3a3e045812a922b0e8c48a4e8d89223a2e32a8ba692f318343cf4007800e25e220ac31d082a0c7a744c8870655224e06e85aa874f1fd444983a6801718f42f440098cb62bea003c00b0012001c3bd89229d0f0eac1bd4d8f855e0b9a283c3dd1b1d05562828507180505460ad840d02aa05445ff415b82b6055c5ff4e8585860a9c3a64e838c5630a2740c2a504fa206a73fc2630da939f6309859a98bf2cf43cf8661964623843308580845719541078d2d10fe220c47f87fb117a2bdc333822b097a1a2c36e82bf0a9a317a73dc6570cb21f9a6dbc1e308be2c2c18787731b6d39e616582269cef01c42514e678cae19645664e658922212c4528be0980315a40588c011811388e08e8119031a06e2611c5691845375647088db1811369e22f81e3192d368e1ce865318821e9225ac4b5185135860598d5d88c211645664d57904a24ea68fc5410bdd33ce0c881b899c31bac1cf87a498fb1bfc37e805c9743083c32d832b01b61fb2590c351161b032418d49cb8b5a22fe63e868c8813083c06c8491007e2f8446f88e30ff620e4443822b01f61024196435b8d72137a160c493092a2ada0eac3c70792017207cc7b10f5e0f1c1e48b0c81471df454b877f14ee1e443c68331139625e46d38451014603e44f283591402083c0ea8cf3151a0b0452b835b153d0f563d887af0cf205c45d0435b9b463582160ca6908a212ac24882c10d1e1c6c54f8d030df6388a160c569121624445918b17114a300c6ea84b283ab11444e5897919e6355c54640f98146369c3be8a970efe29dc3c8878d0662075452380d908a20bb4160835b14d215a405880f90b0a233446b8ac910720ca420280f686b72a3432a89cb12f20d6c5408571087228cc1ea87b10f6632dc25cc703153d0f561dc83bb07a910e61ec8e6306510f5665b805d0a3a1eba1adcc9b0c261ecc3d783b90776147402e42c188a2272c4bc82c11aae29a2160c0d905da272c4bc8569016203e42c28385070e23343d887b314662b245a1816506520f5c1be41d58efe29dc06c80a31b4e1144176877d152e1e3419889cb12f20d5425c8a0114ae083c195887f164633cc5468bb908f22a0453480b98ad63572051cda708a20bb43be8a970efe29dc3c8879306622aac0518a8d01721b7433c81d513ca036416083550972280452b820f08f20cac534887f0ad202c45918584858327940e9845105da0bfc19889cb12f2291c1ad839d03de07e407c830b14d221c423c847b08e62e6452b805d123212445f080c10ae2165c30a8a8083ab028c546879101721b7433c81d315560bb417f877d152e0cc41ac8357140224d4523820f073a0c2c4388ac9064e0f5c1ec8a3307060dec14783d48173028c5468aab05da1df454b877f14ee1e443c98331139627244d6897912ee0b0455288bf10ae21fc44d891d16420d641ab8a01148e083c1ce82cb06560c9c54f8933044e1d34115841301a6036c06e83d707be28cc0e981d50e361c7401e81a10e2a19e468f8d25156a045414387e900ba10e405c8918964322fc43f80a3151a2aac6d3845105da1df454b877f14ee1e4c19889e501b20cac1078a0106aa291c1ce8b2101f2295c23c8a68917f028c5468aab1b4e1144176877f14ee1e4c1988b2319c2279445f8a470972295c23c8b4914d122fe1ce88bf01f229a2670cb3d15560d5c55d8a468a5f04ec2f742c181462a345558da708a20bb417f877d152e1dfc53b87910f260cc42978a57092212e45238b2106b2280410782c112162c8c45f8c8394d231ae3028c0285831a3c38d8a9f0de60b02590c39d09220bb44e489ad12ee279406c80f914d222fc43f88db0656390c19485ad1c82307c10985750fd2062245fc39d167a21cc7338ce089731dfc53b877d152e12446d3845105da0cc41ab835513ca280406c820f007e0cac45f84b88a5f028c5468da708a20bb43be8a970efe29dc198847914d215a42978a4706ae0d544f28a0101b202c4107832b18d61612297c77f14ee369c0518a8d08f229a4555845105da1e44198839d1642074c297830a964319e43798a9e8a5f15a443c8b2f0c0a16020d3c6f30ecd03e62b480b111aa1612051caab1b4e1144176877d152e1dfc53b879306621954679835506b2291c4f2839d1642028c186887715da199c555852f06621df43bf8a771b4e11446798355148e0d644f280d905da0e743c98a971642028c18688711592390c439889b10f220dc5cc81e503ba088c4e489ad12ee1ba40d380f914ae12445f08be30aea399207cc3310efa1dfc53b8da708a233cc11184ab008a03e2297c6df1905111e22484a881f30cc43be877f14ee369c2288cf306aa291c1ac89e501b20bb41ce830d10f220dc07c40a383ca077406c839d0caa0bb44e489ad12ee028405880ad014629a42cb8e77128a22144888e671c860ca437483e11022203c3f68ab50ae6124c344852f0a6a111c46f85b09cef036432a89c9135a25dc7328e67128224043334e6d8ae2210a734c631183d399e2f987a49ccb229432a86e9102220343f68573092616c440f852d1ca6398e470887e96432aac523839d152e195422882ed06622c8418540f9866203e20d3c39d100a)) (q (ReplayFast.packedGroup 6 0x6b44678bd097f302c41a08bf89f6306e40dd8167008e04627d7c569174e1de424a8493110e31927d6c5690922117c2ac8e2917993eae19982ed01b202c40d68aeb10fa03da570cae115d53ea663d800f002200344934fa789523e9626d84dd0a2a120a78fc04704993b56023824a9bc70ae46c3cc7b1b0d3006649879e88871dcc221473b85da300239ccc7b02c20172311c73900e61cea30fc61f00b2188a6a1cd431bc53a5600f8ed49597007c565440986721022160c033058113a62748f1e98030cdc600481380f2204a64fc33f193d35661a08e948a570cfc6ac4445888a14aa4cdc5491335393621e8e4c81471dec05141cf8562073a772c1cd1dc9039e04e80e69f4731ec007800d0022239a7d0cc7b001e003400889289f3f02f404f4b6398f62d8a6c3c00f1b0d3e7607b883911ad3e6e1d887b29f3318145954f9785ea0caa7cac01303ea32ca7c9c39d187f0ccc61f4f918faa1eba7c7cb2318053e3627e85e8908f250442389449f1718145594f8983a619ea7c3c0b1066e0c327c2c0c91f070d3418e4f8187261e827bfc347063109ee13d8277044d3df62d28c089ef70bb47bcce891225354e3ec8d529eef0cd40f18cb9163e32627bac1cd04013dce13286d49ee3032418f4f6f8b92165a678cb2311fe33c25fbc3d917ed3db61a685c90192342272fc6df1cbd3dae1ec84e29ed31254734429d881a104c14e82ce9ecf1afc26f4f6585da0caa7b1c8a90bb13d86176894111020caa7afc45f1ebb18147984f5b828a17aa7acc34916193d5e32a8f5591fe199a685c2ed1a1533c667885809ea709e413f84129ea320140214f4f8caa1a2a761c3411d853d36371880c989b0ce40f182ed073a313455d4f4b8dea1eba603c39d180d0a961528ab49e930e847a3c60f0f451836306845b0b01161e228858688770b0c21d4f458dce0b243a64f4395721a3211dc6770cfa08ec3644f418bb21e7c27086dd0da5317e62f8464974711445d14f3f871a1e8279ec4f90bd11d263a486509e771b743a387b5070a102a79cc14307013cde1108244919702f42ea455b9196156a798c6df1e613cd648686889e67050c2f74f318cce2bb44a1879e9e5f23fc46d4f2d91c221fc5754f2b88a219da794c45117461e7a793c11b023a02640764f258192165a791c4dd088e137a790c4a9089a1b4a78fc6fd08e21b4c2a3844e9e3b0f145624f1b876e0dea2d2c7770b493c6613286d89e230c7418c816d1e213c5e18c8f1587660ed402e4f13863a0c6433c867b02da1474788c29300b93c3e13187370da93c361be838302e20a1402e4985961e2e644c24f0b869e0d440244f098ba2012426c4f078b7a164a782c51f02e201726b7c5771add3c0e1dc87b09e031ecc3d783bb16dd3bfe56283c90f653bf62cd8675063d3bee48088751c9e19aa5f7c6e917dd06c63ec8efb086206c402e4efb8fb20b842174ef98042007c3364ef78186032c0a34d1f9a3e17aa77ac0b31d9e2e045ff49b19362003c008800d11d53a2e1768e8a9de70bb419983269d9f06ac303864e9d9305b40124e05899600a221dc2c9103503e621d8e04800f001c07c41d5800e075271dc0071c752d0e0038b4298fb001c63e4cfd800e33f26a0c0071a8139260038e4887ab001c1ea4b4b800e2d2a1fdc00707f536b60038dac9167001c45943c3800e0f0a6c3c0071b0d269e00389a6916b001c45a4d25800e3492035c00700d525f6003897c933f001c4cf4065800e0192034c00700d100de003803680db001c0364039800e00e201dc007007502060038080996f001c65b4709800e1c2238ac0070e2933fe0038cfe9967001c6594bc3800e2f0a5b7c00716dd2cfe0038b3e9773001c5dc4b31800e2cc25ddc00717752b660038ad895b7001c56d405d800e017256ac00715a92b160038ac495af001c56b4da9816206b47678ec901fa36a4402804486ff05c40b2837e9cbf0cd472f4ef18a3a11fa777c5c900493bb62e481149dd7143c27d4ee985160ba2773c16302893b9614182669db73b6c3ea89229dc70a0c18f4ee182ce10ca76dc3c11db61ec276fc16b036d3b760b281469db723e4041c08312453b66165834511d5020e0038083158a0f2437d870312321f2c3d98ed782de3b4e18d831f069e08026ccc16f063535a61ce87a49597118422c8aca925f195476a892f041a35a2298c5ad0a6216aa497cb09125e3b4a6b4cd69156a089c13c880e841b08346cc868a82fb035c2d5817d01ed3b560f08ed383ae2b32768c5690b0a078c7678459061e0c4c3ba82f302b619a43f6827f10213b3e0ee82f1061d3b3606c80f69d9702c45964db78d761e6a5b6cb6d16212cb622f8b2d1b6d3b261cc81e506253b1e2488ec58ae218ac2d442c5858a07841134c9f870e0bbc64f4db783c636dc3ba8b0a9d87181474a877717a13b062b8862b0b553afe2a387c89d7b15a42d64ebb8bd23ae62a486d29d6f0b2c1ce8cba9d6b2cf444d4cdf8f9e337a151c2a30536102a759c6530e931d242094eb18f260c72757c3b7063d3ab62ff87a29d5715ac2ff85829d530b2c6fb4d5987323562753c399061609d42054ea58c0a315a2dfc5bf0b313a8e3028bc89d4338b40204e9f91362cf45e44e9d85760ff274dc26307e60e0a74cc2ed06660f8406e83289b7b077c6de4d89873636225ebc33307b2) (q (ReplayFast.packedGroup 6 0x1ae423f850f158242724ffd0a7214617a2012c073214a347c1bc877d004a19cc35a90a8804b425c01285412139271e1a79024883b0d3c18c4025a14a427c3be8d1f06ea1ed409d8379212e0d9400b801308a217a427584f708fe01743bf84cb099e1afc2cb802503e2107420d8a98883b2a2c4d489c7152a27fc50c818585da061220dc9c9135a28045468a971cbe286a012c07300e20a54175841b083a2ef47938024a13f42940398017213e1acc339869b0d6a11f428790aaa15b295c5348a970c0a308a855c5ef06f242a2651cca31509424e4809092a153087c0e84c83990629da853c5412141429685090a389ee2a6a850cf191535427e84b83cf213b3c6454f509986320c7c1a680cea12f18ec84c877b212d426e1a287ff120d426684c84eb203142662f683750f69425e84b86732132347c23c847b06f20dd409d87810d92074402e82330529426684b86730c7601cc3c090990d6e087c0e883790bd5426600b847d0a1e17a284bd09706ea347a84bc63b0f021b0c3608fb51a3e11d41bc813b00ba07ac14a823303a1425643f89e31a1629d2849c6671509424609d816d0701423e55c8326a11b04ec3bf85eb0c72422e0068dd0a1130174278899ea10f1b5437b8cff210b3c547f1409d8326027407650838fd241fa840c1e3067e08a283fc3e307ca2ad283ec1fb068e0c82827c00f209d1a9617186a5049541ee1e3870d0f613df646d887f1ef941e668f84fd0bdd41de3098dad0f5e1bec5a1816302da41d668f85ef09fa166a839c76d0ece0aa414086b105c941c660185810ad629aa837c46909b21434227506d80ba40e481f421983da0862835c921117a1d2c5d184b2a0d307dc1904ea1835606b47505067900a0102832c4bb007a09126a5c869059916fe06485be824b04946a55063879e1362830c7cd20651bc602989170de1379e6f3836ea0bf2c643d983c5168541762cc89550049416e16b8244a0b313e43695057802223e2828c39d0819413682690509f1311447c45055855a1db2829c4e10bb141460ce85490576413e0068011123141362a4819d0576003a825c4f91fe1412640c880300890ba6125824905120ba2823cb3d199d41160fe8f110cf9410e24f85b8a0831c9c16c876aa07b0d54217843105ba05ac02e4d5182aa35423d6c7ad207940fe062831aa07b0c6c0628b6e8bbf17fc2ef503b8ec61d6414a5039877e0ef402e50378bd617a409d84f100b9319644088430cb63192448c40b11220c2a81ac3b919f540ce5e1902120631ec43d7861b03a9358e2fa845f1ac63f32817c3c106321ec45bc82910a3e1c5a816cbdb1a4140ae0f7867aa0531f546a05027967a216a1a2c2cb068940960f68318a0471ecc3d790218e1607525a3c94d0caa2d1a80fc04909ad0986130800ea03b0e040ca8146a0370ebc1d6805ca0331ed480bc3bb202b0ee402e50138f9a403c5e183b9196d404636f8ccea01f1f34780500d89222e9a805c25906f54026392872700193c7605e8f6e98f731ec78e41b198f606c2782cc7b1e093c2e63d8f0a9e1b31ec7864f1198f63c4278bcc7b1e2d3c2663d8f089e0331ec7804f1398f63c4a003cc7b000d075663d81d4968731ec5a14c7d98f631f267ecc7b19f9350663d8d409c9331ec72443d598f60f525a5cc7b16950fee63d83fa9b5b31ec6d64c9b98f6326a459cc7b11650f0e63d83c2934f31ec4d348b598f622d2692cc7b1a49267e63d899e801f31ec007400d98f60032008cc7b002132de63d8cb68e1331ec384471598f61c5267fcc7b19fd327663d8c9c978731ec5e14b6f98f62dba59fcc7b167d2ee663d8bb8966331ec5984bbb98f62eea56ccc7b15b1012663d8048809731ec025405d98f6017256acc7b15a92b1663d8ac495af31ec56b4edd87020dec0ca8edca00f31ec30a861100b940160b48b0ca00731ec0ea87b120030a4418f4dd198f600446e84ca798f618ec31e8ca69fff1fa440782f10a553ff663d81fb1cb219ec28e8f109e2b31ec78a4ffb85260a441904ff9818a3fde1a4831a9feb31ec56286d49ba731ec1dd83b906ea017456c84f10bd9340663d80111ba5100e0b28fbc875306746804277891e153c25d4185866a083c32a81e30cd623f44838b0f1592217443d8f4f0d1a0c9c195820d044e0c2c1878533030a09dc201815710320ea2714ce290b593fce30885ee9fe31b6436982b504cd081663d800f001a00441024fef8f861b4a7f6c2b304cd3fae63d86170c32075467e4eff98f63bfc3d74fe998f61f544594fe798f611e46e086770cf6255428f829100b936de1aa87d91b6d205e29f844d09f5048e00b84f504d102a640787e90152048c40b4fbd83263ef27f2c19d1fbd3f8e09d83809fc31af476a4fdf832a17aa7eecb1318c93a161cf82c90815079e40688111032213c0f38e849fb7011c2e94e8f8bbe17640c18e8e9fb325044688c029faf066404f4fd586b23422476c53711d93f4e14082e4843308641244fd18892159a7e7c2f514053f36315864a97d30ccc5f44fcb8c0a1b7c7e4c5691f8f355c3cf4fc5944e078c4f44fc383320fda7e0c5f10bd205940a24fbf80ae189a7dec09d02893dae19d8f6a98ef117c63b4e3b98f6003471d4fbb8caa199a7dccfb70be217a40b285170c4d3ede29b850d01993ed61e785f10bd2059428d86269f67) (ReplayFast.packedGroup 6 0x442a887caa7145e44343d18b3d212a285a886c393071a2812885cd931fde42dc2f283f71f8643fa884cd0d1b26441e7d4800d1f46006447291058caa3cc2880c02500560dd4263851b0e462ac42418591200e364c88091038fa238da880d0b707ee3f0c0ca90ff813e01a287ec975148943e622b8941145e216c5224457910228bc4fe845715250dd628d8374855b1e0c0158025055a06742f08ca907fd0ab601580250a3636fc15684cb0b72066487ad0b707fd0ab628d8485044a18542c590da80570ab4015819d1fbd43c681c831aa0ab0aec82a402b855a00ac84983fe86eb08941ba847e8057009403984fd06ea0094015807309fa01bc28d8615055a11fc54d86bf0f2217c40a2895317e1436e2dc8fbd0be10ab63e28025055a42ce00a844b04890ab60159093004a401c309851b08a211fc26382ad21661dec2f983f721b642343c08ca2a1b71f443958e36a167424c27e800d0489424e038819509fa17c2156c0250056131c30985f308a20aec15687bb0f021dec3b68ca3211b2a245538f31154100ae01283cf0ace005401585f1033a1f147efca9b0efe190476cc07307fd397e4828b2f14ca300c53a48978ace0f3c1bac015048b00ac2f84209953a42d4651879f21262502015c165032a0512012c025048a43c40158673216e08242398fe508f6225c1ba90eb00da43cc356869b0e7e1b5412e805d211a19021bac897216e2bbc81b85eb00da09741ba86d5052a1d54619c6910e7d225e3e290f48413091401590b721e20094104819d21d6225c359846d1245225e104819d048a00ac85b8897004a43943698549002230cc8794209848a00ac85b867321e2009479e8aef0bd23f7c10448978f8a43c41fa8245005642dc33980251e7a2bbc2f4820980da13c47058dd0806b3c5418f402b805642cc7f290f121f2436c8758245004a00d42358918806b08942f783790db100ae8598fe521e243e486d90eb06ca0914012845107da1efc3e3863b1f422ac436982250f02132c7d187af11ca1954015803507ae3ea449186b90d7e006444b86df1cbe199c10489071e4a1ffc76c50fb88362a9287ccfe521e209140128f3d15de40dc2f4825d044a43e436a806b00da43dc6e850f9848a43c487ad03704ba1f0c36a50b3a1e2091401283cf21663ccc2f490f50da61f1c2a48011090201b449190f78d721a9c39f50f585762ac403550f19fca091485b90f107fd43ce0068922a1e33f9412280250f8a42dc2f58d19028a015c7f686d50f860ffa619c6ad1865346668c800ca0af439482b847ca1df3cf433985e909e2382c49150ed8bd217ac112826b1eb5436e85b8244a0af016c7f84ca985761b4a122c0251952091482b847320f2435e0a188f8a0af00946548673048a436c86b8a9b0d66439454f8f3320ad436e03982b3055a13f479985ef00d60dd409d847121b543ae00685411e65432681c8c3a848b438c86490d7195219cc1ff807309fa2a6c35a82450bdd43a63d190e78c0a2982122c26b082a4292083c10704894396287844b08f9438e3bd8a9aa1c340e418f50df9bae300a864d0c907f143765178a1705de0dba86dc29500b9436605f809ea1931f1486450d780e213f485950d585de0e1c1b750c98bd617a40ca84fd00e60fda654cca921920fb454f50c9a19232a40129079028642f42f483750f6a3f9486a83fd1d3a01cc156806b08d619043c290cd0efe1f743b686c0a1ab0fcc82bcac120ad42f627e844b00d932a68648fe5217a0ffc86a8fe507fe01cc3208ca915353f167e28a02995332a41359078a1ab01cc7c650d392863cfc52250d1a19a1db43ca87dca17b1f1485e50cf869a0c6a866c4c70a2a158a85ed0c920f2065413585e90a1e112c85e420384060a52865c333148943261e785e90f8a2a7a135c09b04d525be4b787a0a18f131c28a8484a14f016402d83d0804b00947f2800f216e429a85dc6732185429e85380251fca42ea862c1f10529429e0128fe5001e0acc5b190a70ce60742853d0b700de429c00b801320f205141358059217b3d6c23f50a7804a005c85390bd0ce642fc861800f028206742f684fd09e2099423e86d50d3a1abc39f50c3856e430612f81d0a17f0fcc1fa800ea17b429c01283cf1e3217a40ce90bb801e0fcc54f50b592de2a72853c025216a19cc85384fd216e003c0ce90b71fbe003a85cc17b145d42de15d82b30da9429e85390b9033a42da85cc5ed026a42de0078b630566074285ac01709060f3c02c90a7a14e42ce0ce81950bd9429e00981450bdd2fc60bd8a3284d705840a2402580e20094039826b07fd286635a90a493ff29dc54b8bf114ad09ae4ff802500e601c4009863b158617a468f84eb028a015c0b0816302be09ac50c8f5b8996165a5c4c2ef1711286600b847f0ce628643c0877b0d9207443dd8237046610dc1fb49ff804a01cc038801713fe19cc85384eb09ee150423e869d0d6e3d6a858c1190236059c06850af945a290c50a8d9b13c13d6e10f8f5aa15b15a453a50ab94c615a45394f5b8026074413580571eb5429e012807300e22b041ff50a582f628aa851d0ad14ed427e59887b4a12f288c2b48a2093ff00940398071002e004c24183cf00b205144ff83fea04b181452e49ff8c7617b2012c073004a347c1bc89ff0ce628663588699215127fe012801713fe))))) (q (q (q (ReplayFast.packedGroup 6 0xd8a884c1f12151441e4b38069027e17c4868c19b013d259e12d86d88fbb1f744b350098fba259c39390090e4a003c491496792ce1db231cc4cf153618e410186bd00b2016c287848120aa17bc8498ddd1312004c80486d704ce165c03982d921a1440e09a813f217742ec02e4639899e2a6c39086a3097e132c87e8ddd079e165c88186390f0d440e2f581611f7a42ba87eca9b21fa1c9c80487251ba143f654d8721099643fc23a8597212613dc87e50ff879e1b4a87ec6d504c243e412b908aa1f3017413380c100d5424e2f490930bdd1c8611286c70e421b4a267ca9b0e46133c28d8567200e11fc26391031536133c3918567154e019454d851b1b7e11fc26388f9004a1e043918567200e364c10185910be61f244bd86d50bca095c8458069013e038487e90f9145e3f4e1ec8a44899f2a6c39180251586133c2638fd30fa21f2471b876d0c7a0b6c36a800f04cd3f4e26786bd098e132c54d87230da61b5427883cf0b2e43cc3dc876d05523f4a879c5eb21da1ce404d90bb9b2601a284dc26b063d3f3e1768fcea127065c1354e97892616a24a9c11d12a63a5c08c49b18bd226c41e75055844a11fc28d85e89f87184c2b34d1785b61db263ac00d028926c62f490ed00e213f2267c781044a11fc24086c700b2145428d8ff31582002c2f48145001a1cb416c87b90ed900ae1a5831a804b00ac01282ad1f85039e1dc8c74804b039c01580250a3639dc7e184cf0ce61a6c70590070ef6115a267cfc3004a146c0738e77005611446df848308fe18542c88613200e133c26386bf0d4e115c1eb83f307da0fd447c81b91a2e3e8c0068e3b1f523e84680801911ca3bb436f86550cce426c4d84fc381ce3d663bd8a9e9cef1ab435c847e9a1b17c462dc1650c4d039e01580e715360ab622586d9216e2ac41bc85f1033a0ab244bc25d0db1046e2a5801081cf00ac012851b0236401c44b80e70406316c34f84571535316e012811b112e146c07382030056114423f86ab0c26401c2f9845704111a665468aa518b62aaa101c6b10d7a11fa073c0250236401c01580e704060fa41f5869908f21b2454d8d0f1a2e43ca101c0e7112e009408d90070056146c34c84790d921e141018d0d1ba70ff40ce90929a1b01cc03790bb0c822ff40354699804a00ac08d9007112e039c3618a9f0407097434886d481cf009408d90070056039c3398203075a0b8414a825d1535080e012811b0c26039c34c8479112e38143ee82030f0e343473b83fc840701cc866905481cf009408d8897200e1644702802b0a3636fc23f86a31ba60fa41f583ad05c2080c073878684072a6c12e8d170405039e80383ad006a3d6414183810bc6039c2dc4dd3804a146c23f86a3098e36fc44b811b0c2638143ee90550f0e34361fe8199033a16e244bc025023600ac44b900691f318ec39a8d0c912f0fd41f98a9b04ba345c36a873521e50fe639186d482370094702802b0ace00a425f869d0d5e046c1fc44a384b223e222bd0b704ba1b5436c841589ee1cfa1fcca9b216e3b641fc84f70db20de42f843f9a16e1e1c2dc81991c75091656c83b91b59046e012856700521abc35b86730056146c54d83f307da0bac7e1811b15b2374c12e829482370fd41f986270276115a015c0250a3600ac3398897216e046c12284a30d6a382c2c883f9082a2fc2122c017048a266c0ce80108947046c44b90b7094606741ff4ed98bc21b4c2a4873e9c0b162c70244a38236225c01590b70ce600942f983d721fe11e42c8858b0c26401c1fc8ed907fe06640c7841521721a7c35882dd09461cfc3ed85b90daa285c142843706a6425459e835d154d43fe0148e05097e1a741ff8199215f16e43c3411b912e00947e1877b02353f0e2f087c70da50d765178c57142d046e0128897048a1e0c01590b70be6046c23c85910b16184c80390af0f020d747e183f11a2e3fbc27b90f29f870f5c1fb8fc3221e063c08a8243022d0d7644b90b7004a17cc1eb86c9009a1c8c36986d509ee0a04866876d0fa2443c1ae8fc3023142be0128897048a046c8038591005611e428d8781215e1b24880910aa15f00ac44b86730e461b546aac285063d046e44b802b0ce6009428d80291c0a133c34e86b70d5e441c85b851b02360fc4619862702ca115e2f884f72115046e1eb835d07ee3f0c0c7811b21fa115c44e90af144227bc5318a371aaa2822857d0fd08ae22748578a2f21fe27f2883c7bb14323fac3134245802a13e41224bb98faa2ee27efca691436291c7d989e4912f225c0ce8fdf0f8a225a859c06b2115225e01290b3112d28660b78171063d225e0158673004a225c2c890e315360fe420a8a189db301c476c5101a07241f21bac375154d225e0158673112e009287fca451aaa285a87ac16f0c4d32a60e8806a98671f3c5dc48978a36382c54d43758f46115c4a042ad8a920042015c02b004a0ab42f08ca9033a0dd41ff87c700c90dd62b3801713360042156c2ad005600941ba88970b2211ac8809107200e43d4038806f0332065461990fea11b2a245498655211930ce6198d929a2f096c68b800ea20f1ae43518786a20300940158375112e11ac80386130b22131c28d8dbf0be61144880911107e20fbc88986a722121cd40079106a227444c39a800f21e5444e6868d9321e54446803910b8f86) (ReplayFast.packedGroup 6 0x165a4d3c4f70f1e1dfc3c885970632032c4d383d10bd60a144c086d49313002c359869b0d5a19cc7ec8e0b0052262435990e500521ad43398ff3214a1acc87286730696424c18e4ff38d6a429c8529093063d3f663bd800a9f1b2a0c4fb8a3f129a28427bfc3d9147d3aee4388ac9195d3ae62b48c969c2b297c3028a94832f0c7c18c8351019d002e55481970016385430980290d6e1a742f9845118661e0c5178a9313fa29945228a75195e3e3c43f4e1595521e0455480250016065c70a84790f06401c2c8851b0be619cc2288a2f14aa2a9c5498a7509223dfc35889fd041e3e345228ebb0e363ae4347903912162cf41ae4f8d871a0ce41ec8374995f083c6574f7f952629542488aa70d922a842ac84b3117222f459e88f506ba194c8808a45035a3e0c4f14eb985c21f44219842f052a438475c81b306c13aee3e88e370f9214ec8664eb98e5a1c8c395800f04d9041e3d1910d020e280a70ac51b0be619cc22886270f062a9c5328a75180623444a08a1906b938167ec885a9b4340e47bf4a31946218145104d0f8336064c2f64ca99b4229a262ad0730da930760638596970b13dc75d42d385a60a52368c2610da1287627b8eb8934f3fcc1354989a1ca11f482b86d30db20ad402c80131c2a01c439f400b80162aa2368c6d51bc632a439f400b9536002c3d787b900161ed43d785eb0bd2058c287805d050a1edc7fa42798e9e09e43a542a186e20a841b74055826a0172005c0550c7a065c4c489a70f0201bc3398451001617ac287813f220601a438d86d10f06074485482070d6e29545498a75154215642488b850d1d269e31e80711f19262631e8071001617ac28784fd0e46440a3e0c00d02721a6676f805c820f0e7450e4055832e262423c847b0ce6009454d8ac3134e1e043c18c550d9230743e0800d0e6e3b7c34c82d70daa01742cb80550272041a3e0c025032e19cc4c484791536269c3c18c550f021b2460e8ac301da343c2f587c10fba248a687c26b028a165c0b1815f1a1e175260ecac30fc6381400687371dbe1a6436a87c9039e165c03a85e7020f175460e8107013d38168648dd0934f262454d8ac3219a065c33987230fba1b544d385eb0f721db483982e105b6099a4d3c7230daa1f7487790f3134d34160b18d049a1f0d4c089824108592b762488be69363297c52c8bcd149126260cb802508a21e0c3c08a9b158626c468786b708ee315470287b90f82179c3ee86d51312003476f82a900ba42cc770809f154e034c3148a7514ca31ac56e8d909dc305b47704e059586343c23b85eb1c0a1edc3ee86d521de0174879cedf18e943be02b813900d6099a859caa71cb728bc4fe8a931542396c5224e05958600943e48737001a003c8774c5598aa17a2687d0e520ae0ad400749b18d5e1c8c3ee9056931318ec8594203885e10cc1a98cc2832f065c7e18203131201c46ee84fd09e21ed459887af0fc2065c7e189891bba0f3c11284cb1c221ebc03884fd09e218f43db90f2931326c40cb8fc30406343c36084cb13121ed423a8e110f5e43b41c2909f03aa028413587e11a3e18dc3de87dd1f9e28bc50b8923148a432c78e83d9061a21cc84a4099813200da4c4cfc3079e26242f44d0f9362065c7e18d0f1c0a43b43c287810c8126c60cb8fc313622a7c3dc87ae9c2b051413085490bd91a6615a84f10fba1b5412b90f8856b1b4c15a86d8832f065c5544691951a385434c423384ae43f4035419795361a440cb82030d82132c25f8233098e23e422889890c7a28bc5448ca7154e2a4c550908d0e6e195436f85f30fba199c2cb892315da030c4a18f81142d43fe39b8d2aa1fb085c0e850c98e6e42ee3ee806a9313159c24183cf00b2016c4c4423384662aa2857c1eb03a13fce037873f22053b8e2f484f70b2e43b4879806f0e7d08ce1018a9b0d22065c22882330be6423276fc73704ae1b52399c13f00d11b2e36f8f8084672a6c2f585e90d22065c10186c109963ed423a80250b2e43b487987390136062c38d86d100d207ac3db81d1040e08dc1198435145e2a245538a9315423d3c36f8af721a5065e3558d0f1c0a089423f90550da63fcc02c8733032e31d2348ca9b04061b0c70286cb0b22401c3c086c321721a4436a82851dc51b2e54d82030d961b0c2658e050f0a11d476f87812172165c06180cb0d2225f4804cd9300b93b7e54d82030d961b0c2658e0508ea165c34890f29c0b343c2b38483079e016c36c8ddd04c23fc25d8c7f91f011c860fb831884072a6c1018fc320122a6c39084cb04063f0c7a58bbb0f6a1d4c87f84751c2207540b686398796133e1428ff484072a6c01284cf0c7242ec28d8e050ace401c6df847f04060b8435190b920723b7c864875308662ec40c890aea19342e46c980692192431614186d49dbf146c81c8567200e0b8454d8025218a1d4c219842f06923b7a862c51b0ace401c2c886d50506438285dc639099e2a6c87e8ddd09e20f3c1128203099642ec3aa86d12172165c06580c3207201748628068a1772a6c87e8ddd044a132c2788203079e133c2cb90b90196030c85d50fd953643f4804c2030d7a016402d850f20aa26262f7898900263fc23eec2610da918e62678a9b0c72146c2b38591200e11fc10184c70d46402403787dd220e179436890b9221201a404f895101c2)) (q (ReplayFast.packedGroup 6 0x1acc87285f102ca017462d83b90f1236b2169ce770ce6002c11580190a3600947738ad90c320ee46d687e105a63c3425f84c72182188c4bd8bfd88da2ff46e84f0da1ca11f42b288970892188c2f8854b02820042773c0190a36009483b805d02763c324bdc97b0a9537466e881411dce01a283bc0190016146c7df4e778ce6002c11580190a361abc872847d089217c40b2814100ba39dc1dc8dad0ec21d4c08d903a9cef002c00c851b0d5e43941158d0c84b3083c4f7400b84b21dec005420983ee0c72005c22b0032428473b86130c2a17cc22890770016005422585f1028a01c485e8208a0ef00640129077153d428600c9007004a11cc00590c1153d39de54f82590d5a1ae411280190a361aec73b90070b222b4444b828505060c7c5f842598032146c012825921421b0423590a4a1432aa485090cd95361c8c55850a580162a6c80390a5112d42be10b90aea18325ec44b411b84aa046a85ac03b006e16e2852c5e51e19428600c802500162a6c83bd00704ba41da12cc019004a11cc0058259153641de80386d912f71794730425988e6401c28d825904ba435c78647558d5a1ae424246a7850a1b62115cf9d0efe3e743bd822a8bc742940ea829503a6328c5428a611d7229c21e1c7d5078508ae1158f9d0032146c2f1897f0eaa12143538ed9153d1d567ce877d0032401c1158981153e00642f08ab10dae097400545e384563e7400c85e10d3626043698a9e84573e743bd877f00323e74356851b0d72121480385910d76178c012822b1e1a41dc852422b80323e74356851b0d72121480385910b161aec0268e770d421784012845115622b4450e897b0eaa097414282830c82066c0c8811508662fc41908331151a295c54b8a01146639c44f2803f0455427650f89ed14a232bc51a509b834a2ad27cecf9d153540562f18e61200d402e4bd87b09f3b3e7400c85e1056a2874008863d15513e7600c85e30a360094786800a9dcf09641c146d187560d2c1bd82a9085d0b4e80d82d300b9006600c844b0da21dec1bb8a9e857b3b9c84d423785ae10b411b82bc9ebb28240f189ee9dc71ed4237901485a709541694cfb8ad22f324bec25504620a52368c01908962a6c1bbcddd170a0ad4008421d85ae33ca00cc97d0ef62a7c4be800b19f6006457785e90bd640dc0a08377051e1dec2878e7709ee002c771821d0da13b8e2878e7709ee01ac7ae86d4803325f48668cfb0016382c77180250016006428785e7079e089480d84cb0b2e05b47374ee3804a002c4be80190d66382c872850f0bce0e0c80d825d0f1e39bc0b68b4a99f7002c0128ee319f640da7aec73f21ee1a6c1124ee392fa1dec012800b198e3b8c4d1cf33123125f654d800b004a268c7ae8a9b0016009466389a3001600944be4f5d9c16143c70585e709020e0c12e826300ba05b449190d121d525f64be8ee38bce0df2705c5ef06ee1b6268bc63d02863a6c87549a39536002c81b825d0bd605042f484f7004a0dec577828f124634944d1800e99e7085c15e4ccb8e5a1f4468b4cb387721ed24becf3312450876860821d001d25be12c81d0925b27244d68a8d1402061450d48e7952e280452b8a77148e10244f2423184620af2472c0d91f39120613283828033002c01280190902146c2c8900709473c546658034890312043c780190b2e030c00584810946009447290550ef61dfc4be84810016006425180250b2e2394112877b2139239606180cb0ef611d478a805d20162462251c67308f61e4478b44818016006424084cb0b1e128c11290ee894719cc23d8034890300642cb80c31246002c00c80250b2e032c06184810a1e4282240cf1500ba128c1bd40198016009400c851b0ace00a478a837d02863d7200cc00b004a3b8c00c84cb09021e3c2e744818b6617a2088c31f02220c6200cc00b004a3b8c7998b7d08a232cc241848100b243cc35c86a711ca24643c1801891cb3c644728385194642d4542866715da250c4b78a9c91cb0dec0e68196803324ac47388e50032249c49686550dbe322c6354cb3801600947718f330ce643cc35a86b31c162ef402680590bd237743bf879119e63c9c65950c1a182003a879c00b004a3b8c877ca9b1e663c6449150e18e464222864cf1900da42f636982b50e7d3d7633984771e2a00d41bd837d0e72128e12e84a29dc7143c1e78f150ce60dec1be803502861ce412e82592179002e77189891f8643340054ee380161df40058f5d13123b8c35c8e77044a43224bfc07312fd3b8e0058f5d13123b8c112847f2193146c3c78fd9a126165a771c00b0d7e3f645f8800b1eba3b8c2c8900720ef1e44864828f06353b8e2658f5d0b2e429c7ae84750016132c2cb80cb00ba030c4c48fd91dc61dfc4be89811b25397672e8aaa9ebb002c4c484810d4e1ae47ec8451151a2aac54b8aa514d219547ae498980162624870878920ed43864c4800b0d6600a4866c7890f5d269e5198a97154a28044618a469313002c35a86731fb226244d3859117e243263c8831c934f002c35a8fd9134e2fc2853d09320f213f4038826a934f262423d800b0ce6269c1a58ff3a0720c624d3c98900161a6c3568fd9134e31246ee8ff298930ad45c28c48934f002c7ec86730d5a1a6c4c4847b0d6a269c82bca9d1cbb28cc54b8e5d15493fce83c826b0f1e) (q (ReplayFast.packedGroup 6 0x9b41e68230a2bf0ddc012872322bd26fe4df89b9136d403e8078ad90e1a0ee45fd5165a2ca293a873d0e71539459e3c18aa8a2cb2a0c52e8cfb14d9458e0d68ecc8d8f2aa43c18ee10b36165c26585d50d8e06d41a98434a1db1854876516187e63494035515ba21a1e82876c5eb026a40ee8768763a2b617aa118c06b04620174060859a84631d8c81d8257046140ee12b903aa2bf17ac881915b84d6166a6e1cdc30c76158a7f7c05922b5370e39187c91fde0bac6e1476d8ac61db28aed15d22bd0dde27c8376a2bf2b64450515d80ae1c8c7fa828517f5178e02b85e2a2b7016c8704f5b9eb6017211ec34d023a08f4190515987e218f43e443f78f8a0fdc2f551578ba6135a1fbd10306f20fda7b7c0c71edd0a6e57b89210e3e3d3c14d874ca2ab350c6c84e278e3e1d147138ab4a2a709748a3915195a224628a7c0ab159533c61a088ff164621cc6788b0917a215bc56587771b11452e32a914aa29b2b1430c8ad70f65452e5848acb0ccd202e40588b0a29337642cb453d9f6e033429e86d2a28f097479c51458c2e405c3d851438b92164a8a0c6170f5d44fe56287b485a31c0c03a82d11fea1b642a1873e9a0f04ec6839084a27b0d1c1e0872115b144ee3da90cf018a2b1289cc0cd09ad3fae7f58efea26f24e486b51358e420172899d0070b25416e10b905aa263059c0b4831aa25f084c3f3512d8b923c9286fca6914ee32a486f512b8dee441a894c201039a43da893ccff221d4496887904f1232098c79c466b8cd62c7c61f512385660df2890c2ef104941d63098bc31e961ebc5b78c9d02c641d288fccff0e4e34aa2bec8ff10e615f4470452f9a4a416449186f919fe13e4803852ea23b1dcc57d868c937301f403b89b92237124425d51198922307a88bc2151e9d43ce37c90f2a22b0ecc390511383ee4262494d007156217a42788928a21f0bac887800ea097005c825511183da4262887c7270fb9442e0f5825b0529442627c8938a20f13c478c4fd78a963f5c006510189f20bac1e18018a1fb366402e50f9827617c287bd08509e21b62842d08500b943ce1d982df04ba07dc14a50ef85da210a82ccd2520b2248a875cf19198e13c480d50db90fe32ba86bd007206d3d6e80385e301963d6a70cce190625434680d90a0a19b1bdc278856108ea184429050c785fa0b0203dc07900f61042860c17b144d34060068d008a4f149c34450b983aa1ed2852cf1521430df41bd813b04ba017283bc03300621a32822cad9206d3d1e278852098630e947a3400788a230c40034f7585063dd20adc60f02b61e8a805c1ab0ca53efe2cd85c91bb13ef602d90449f5713c484f4f0d8186166a777ceef03fa2b646e54eef851e1bec0fa81d509e23fc2773cad90f6939fe27c873d1e7a39de2f8816518f939261a38df69c0b17245574df783f6392433e4dd18ce21bf47884dbf8cb61a226dac8071b6924a639c859a91d724a483688ea8bc7032c2f14c5b87260bbc1b64ba18cba2e8260bc66f000d2ff61d6828706f52ac680385ea931333945e4497da1d62bba4bdc28f08ae43046e549518d621d4c44bc9350da9091612287ae8eab2df40fe8ad88e7b13e422786d30a8e42f2311cf1904ca074427b86d505721cfa2f1d0070b35152e0a18aef1cc20df42f8900702e2144431344858b363bbc2c94483804a19f223ec34920d90f0e3938e7e85d713dc39286d284db164c2cd80c90ba908ae14790068237016c7df411586fa0e04159826881cf1fb443140d186962542012c0070efa001c3c08aa8803300440a085f08017295c6fb8aa4800f001c3bd847d000e0f0c115800b0032146c068848509061dfc35f8755079e17c430c8ad9002e00542f98451004a0514038806f217a0bac13685e2804b0064003847d01ce2b62003c00b01a2006428d848308fa2b6400381151535001e00580d1079e006428d8483045611f42f88619002a00940a28071000e42f454d4007801603441e780190a36120c115847d0be2005430c8025028a01bc6df84850996436c56c85f3000e2b44142900a800f121435e8483002e1144651826d1cbe42e400381d52076074c3358a88804b002c06883cf0032146c241822b08fa17c456c90c71b7e00941dc88970282046c36186230a960044168897c8237002c06883cf0032146c241822b08fa17c40a08ad90772431c6df802502361ec2339ca9313fa2a2460b8a1682371d4c08d447d801603441158fb485a729141ce8a1681a303443bd801908fa002c16989890456034430c844b0be2146c3aa83c30d6a00540a2806f05d6005c0388ad90ce642f4136829503aa2fc2263c1650be109063188afa81a32aa400c847d15b20b4c4c480d1022b2ac4568828515c5034655482d3131211b401280190456002c23e8619089617c47de8015028a062c3c18c33219a1b242e7806f00e22b6400b867304da1cf43e487ab21320a540688241022a29946528a2f148a278c50b83d91f5511f616989890896002c11580190a363432224ca65145e29147028a7485a70b4c3bd8019004a3b9c56c9035004a00647738ad91cc2179416984491dce131c25f801915b20ee4115851b004a2b8c1bd854b04aa2ff2224cee700322b641698e77001608ac28d802521ca11f42b284490be205041dc8ae30237046c1bd42d3801608ac00c851b05a6) (ReplayFast.packedGroup 6 0x39d2121caa9048617a427880e70bd62b0c79e82310d860fec5f48ac50f5204e449184cf02c207b418f44cf9552090c07385eb148a28bc1ec82f5023e2b945328a931512195450b83870f06133a5f4d1030476422a267cd8d06df22341b7436b9cbe452a121c0e715b21c0c6c9826f0c3217cc5228aa915ca29945498a890caa28bc1188aa1138626944b885d7099e37d47fa84f9049e248c3c18087048629d417a83d9142e432c2b483871b3e02cc1b58acb1bcd0dae1c383d905ea397c6018667119a1b845648889101a2fa46fd836a84872aa457286c10d861e0c1214de7987e3ae443b887108b22bdc5648b991fb9353617a86b0887f35344a0418b87de0fc484540e7951208c45508aa70dbe28bc54986550d821b0c55480e70bd617a408f84f105ea070c522878314ea10fc50b818b0d6229920c5d039068e40ec7ad83f103160912358c6051f9110fe544823115422a9c36f8a2f1526195436086c31f0225044808d8d000e1ac453241c385ea0e3479f83d91bcd039e544823115422a9c36f8a2f0d862a4c2f9879f211a250449d890111122d540e98f0301ce0d1c3958ff281cf2a9c5448a93154224045aa8a2f0caa29141c68cc1012b26944b882f507b20dbc1b688430386371c21f809501cd36366c68a7499830b0c38f8cc09e072a9c5448a9304622a8436f85f30f3e25044808b55142e07740f282ef1286248432a86c109561b0c11189a512e22aa42eb829b108610fc78184010f0629d485685750fda001443688b1059a118c2ab87509e07285c1c989470ffe24ec4448a4521960f6420690d518b606ac04a82989cef290c65789fa9c6f184c3b144f380e2005427981450be137066e585eb051e058c02e4d3f9f7e164a3f8c7b71fd50a66205840d053205dc3f848b38f9e22ca68ad0b909e21b4a121cfeb15522b6430b86190f4e1eac0fb80251b26345403880cd1e4224fc034831f063202ec12191569a2b07dc76f876d001a4262267c3fb15b218642678cfc95cb184c2f5903b1e7a17a409a84f1158a440a566c6e51599254639a8d148ba7174c80f49299e7a046c27c8f3d1cee412a47cc9290acb07e46c141898cb619743f482c1031216a2261c95b09861d8a268cba1102108ee3ee87c100d508de36482d7182e1cac313816b02ca05c411b842d0be21b3c11d44a580e613dc3b686db0da6099c37e80170aca23e43c184a48987256c6e085eb09a2130c4a8495b8c2a401c63e90c51b05254609a8c7d12923d1c881476d89ee24e21e8cad5050a0f423acc34721e11d4e8558d3e8e5713c457246b18bd213c42f58f3d2076166c2c991030e7217241488da11bb109de0708f9e848b0b742164231955209dc3a98aa9046209dc3958a9b048a1c8c37986b08e5743b455446b19e1e440436a908b04ca31d213bc2310d5e2aa413b863b194e1cb435887050f9a22845fd8ad90c2e0a2c3b646b184621abc5498aa904ee18f431d8c170d62315454d46b1954e1abc31b8a750c5228bc52a87d1148a1ac45328cfb0c0a409c46d46b18d5e1ac44ad8a9a84ef2aa48338a2f04621ac44fe8c1715522a9c4a8872b0eb22914665908b04ee45623acc2f51b860f6443f8a9b0e461d82395c72b0f921d6454d495192a22a9c5328a2f04621ac44fe8aa90fa22914302885b128222046e1ccaf152525465548231182e254454d4ccb8e5a0fbc3e449518d5e1c8c37987590cfa1f243c18f0312a10916382824498eb0fd42a58068848b1f341224c558e461bcc7f78dc30daa1f7462a8e371996099a4adc6370e461bcc36a806504da256a0afc18b02be31d2781c1fd200e09b23acc7230de642dc1fbc6d51dca19f2118caa90462403c1fb470d95b21c3478143f784622aa41fb8753994e2a6c1e18cff02763a6a297cca70e5a0fcc29790151a2d0fde5548231225e152c1fb87590ea6416454d4f359e6a2502897caa904620fcc1fa908b21db2a6c263c4f71116131c56150e189ee44da118c2311552419e54d86c78dea4572118ca2f15262a2432a8aa9154e08c420087d10f0629d43638a650ad2419c1fb8629194e0a5c17a8a650ad2238446d884311e626943028ba7190a12543278d91181205e44095067945e0fc41f7908b05ea1cac5538a650c0a3f1c54d86dd1a291b1e55482310fa2419c1fb8ca715362aa43e8872d05b601943638cff1dbe4382833c23115520fc41f7908b194e43b44458a9a911f15d43198ab8911733fc17543f78f9209de3918a9a846328bc5538a45071a2a4c5448655155208c453286050f4624ec3c18a750ad20bd44124231948a2a9c5178a891526270c4d2897115522a6c39182310f0629d41fb862907b20bd43b0887f1172236c4858caf13fa1af452a8491179a38745b385af183e15d41098afb0fd2419c13b4761871a2cf44458f3f06da1b746d943f78e4628bc5538a45071a1f2487683d719fe1b5436990b71fde093c27c83f705ea0db42f9888f128e1e8a118caa915122a6c118890b10fe1d645178aa7148a0e345498655138626944b8916714ea0fe41278caf07b20bd44fe836d0d7a22344478a551202210c4a3849117de15cc2ba8f3f12962d9c375912f101908c63ac80250ec21c8c5178aa7148a2cf4439885b0be60ddc7a3878322be18f43df8ca7221e248c11889fd129a3c3450b42318ec21d640128f470d7a)))) (q (q (ReplayFast.packedGroup 6 0x16640248611200e030c3c88d0d06323c44142853d0e7a1b6426b84f70951343614881f10e7a24624a9c4a512a62a7a660d1310861254e04a877f12a622341fbc0950d6a1acc0268c170f221e3c73f8fbd1ba219f40fa8ff109ee13c41fb805d00de01ac89880bf02723c9c5f4c0eb013d0fde39f83f696eb117c52b4953899e254a5b0cc05121230aa4a9c953012a2b3e3bd8aaa91f323e45464953812a254c529c77b1465254e04a895313f31dec5464953911a02543bd88f88ea727ec3a990db148523e632a8aa514d229dc36f8d4c911b02543bd8a97012a1dec35c86bb009a1ab452b8a33111a1dfc53b849117e229dc50087f113060bd410789e512260cf406c8e88911b02543bd8a691556181435c8a570d5a2a3422f865514661dfc17a90de8fe303241a885cb12a51cce61b890a8d8327c451c8a0b067e0bbc61245d3914a212a2e7c45f06360c6405081d316e915960e58038899f1dfc04a44c394e20a666518a6114a628ac2b48491053227e2252c77b0129112630983fa88071c3c8a04375866a285a14cc2f51b5e2f9a04ac095153508f62f484030be108de4f1821d81b2042619e832a812b025460b8a2f04622a845498aa902121bec619867d148a3bbc50b8387043a230c4fe421d8df619f42b281ef15b23fc42788dc08213025460b8aa902123cf456185eb0bd213c410e8737211604fc09a8448843b08c410e86c9155204242f484f10bd62b0c79e8aa7012a305c3c18be914ea19c463e84c3026a04e4532908b052e0af43028374843b2aa408485e909e217ac5618f3d047a025460b821d0e6e422c09a856500b908762788be918fa1b3c09a81392116248c1f7821c821308f404a8c1704622aa408482370d921e0c14c43e5866a2db214cca2f154e1cd439b908b07e227f414c8a650e3617cc5508fb9023624a46c784a90ba606cc1f283490f6e10d21f2ca75145e2a4c4e189a512e2285c1ae82ef1282250c468890d1b1a2484601856f17fe0e3c32d8e031c4a2b3a14cc5f3200e360c0e9828f051207f450b8b6d06620d0c21681b313c508de11e81090e3617cc5538095182e08c45508a930d6e23e452a8a6522ce29d472485590ad228bc4e189a512e2285c1ae82ef1282250c468884312422ffc306856f0cba196c13c8ace821308f404a8c1704622aa4395895b046e1b248b3829907ca422c4b583f11f72189c494817102d60594254842d033e174c082810909ad0f9653a895b14ca1cac2f982971f72189c494817102de12a42e98ff706eb28bc17a856913fa2a9c54989c3134a25c450b835d07260cd44a08d9f06ea2e7442180ab07ca062214cc4f71a1908de04a8c1712b6299439585f3047a2a9c549823115521adc52a878314ea15a424884a5046e422c1f886271c9205ac0b2835d033e25040698e32846f305c4ad8aa907de08da11ec095182e2aa414c87350e6e422c11e8f3d0bd617a409f813509e21126491805d03e6360a11ec231012a305c553829908921c6c5508a9322ce396c53a85f3145e29141c687a3127622244a0890d0d6e08f452a86fd09e22e3c2f886d90eea387a224c8f91cb50a665228aa7145e2aa414c8f3d158617ac2f4811f09e2070c36e8be88533025460b829911f22a9c1188aa115261cac8b3823c85332a9c1188e5a847b299453a85690be628bc522838d0f4625045ce88d1138626944b885d70d6e2954224849108a6116c2d685a917fe061c05080e7142e07ec2b2867d00ba2f8478285cf02d608f44f140e7811215a41c687a312760bbc05988250cba1fb441f8811025a1b9c0e140959536025455488b3012a2aa407387350e6e422c0ba871b15262a2432a82310d8628bc55089c312e22a9c36f84cf1e7a17ac2f4813f026a13c436689230f0601740df8a7505ba0bd488583850f4225044a1890d0532210a267ca8904622a8455386df145e039c55487350e6e422c0ba80950e362a4c32a86c3138625c42f9879f1282250c48684cf142e1b04532878314ea363414d868905f6431a360ca9304622a8436f85f30f3e25044808b5503a618446d044cf84622a8436f879f152625044808b55155205d417781dd0f061b7c3cf8941121a250c5498655138625c453a8fc705330a6c34485750581025654d809501ce2aa43f88299012a039c55487370e6a422c0ba8a4515262a2432a82310d86088c3608a2f1542270c4d28971142e0bbc8b38a75099e184c56c8a6504de15a46c6884b0ef223844128e4b123e229443d8887121623f423090cb1b162c4c0f344cf948a285c1c382ef0e6e1cd484581750e3619544e189a512e217ac2f48661026a13c436681bf00ba0094865826f1a7e0f646608a65099e0b045b0868908b2118448587ed10e6362c4084299812a039c55487f10531198679e87330bd50a6636e8025148a2a4c544865504621b045178a1705de459c14c85eb023e34fc5328d8d07b2223486a4299948a039c04a8a1722ce2a4c1188aa114ea28bc1c382ef15121b8c38d86550bae17cc3098a65219636342b4866107b2367c446889d121643541b684cf0166225414c4cc1858608542058f4f161e2262572cb2317a502565228a93151219541188a2f15422a9c36f8f3f071a250449d8cc1120222245aa80950ccd039e0738a9a8f53160c121c0b3229d039e55480e71166090a267c0db0156) (ReplayFast.packedGroup 6 0x32d42098ab5059235d22d1c5a30eaf1dec54b45a38ef628cc06887570ef6168c5838a691ba227941a88958960f1dec519809501a2168c3bd8b0714d137ee37986770cf243940fe81f51fe12c1e3028a47160e216c4a08a9f11021bcc6578e5913e12c1e3028a4710b6250454f88d10de63cac63545a38ef637ec3ab8a3301a2025453485a312522c1c0e9910d0c0a291c083894110ea30fc50d4dfb8eae1dec06880951beb28cc0bd8a9f1bcf1bcc5a0c6770cf243940fc81ef1fe1039e2488569020e32444a0845b08a623445ce8bff19f616b40c380e692b302544ac8a7314720e344618ffd13e125663028b41148625644da8987146a1244611855905ea18c43198d3d9a7223cc4a086530f3e252c1ca81af0dca34f269cc56911a22e74486884317fe16b432d865d01122bec3f4868f0e3e2ad25a0c5690c0a216c4a08943128a234444088bb124223dc5a08c6b08a219ec33b81fb0dba427473b84910ab2183425d8c950ea2194c4df82c91d41270638f88128b4744345388a1321d215a44a088d1173a2d3c67a8a4121ce270469c83d90b45375e8728c89856a3b9436c45a386660bbc0838e011912250431885a28eaf1dec519809501a21dec3ab8a691bae17341a8879b0fbe291c302885b12822a7c46886f30cee11446414dd78ef629a44f28dd18c0a291c686885a8eaf1dec519817b0eae1f7c6688a148eaf1dec068809502f628542e68359008e334454f86f312520bac33c84a903f213743ab87650daa073c7f04a15942a29a2648cc91020d36be5ad8beb85ea0cec5f54da7879e1354226853f095136661a18eca9b17199418840d18ef603426acc045071238b2686c9470ffe3daa4f4cd57157903460688a9691ab3d7c3b98c8e81a31dfc55580d111f228ca068ca970efe0342460c28f00b903465558d0d1182034427588d506620d541ab877f14d22aac30289e891ab1dfc54b809501a213ac2f585e911aa2ede6868aaa91ab1f643cd8bb711aa17341718cc3175e10dc21a8163032a0f4c5b1828f048d2ede7e78bb714d134363028a6889d71f6404a834b0efe1e6c2f585e91ab2343481c84f10a2614342754d598ba2353418d903909e2144c2b084eb89d61d9c3b882af0e81353604d8161019d343618d810d04d6065421840d1952e1dfc0684af58eee2bd418d4c9b858216a2068c0d10fb217cc4604a159556291c4f28a1b05de3562068c5f301a21dfc50a4bb7951a32a45bcca57164b195422f8532942b28cc21f8a96918328cc21fcaab148e2a34654885b0caa10fa068c5f301a20cc41a5835506ae1dfc4f440d1812a034417184c384122c9431342098a3e2852068c0950efe08242f980d11182235426140d1812a082411e86270a3e144428b85f10ece1dc4157874100e209ac0a2801301a1082604a820905c60d5454c8b2582e205ac21b4a9999fe189c50ac5170ee127a67e78a6902f6425c5018fc51656274246ac79b0b9a3f3c534817b212e27a45018fc51ae62742104cbf1012a046c1a5877f0f363ed410485cd009208f467f86271116412c2b084a909b108f61df8d9884131dfc1a5811b0be601342e8906d00b21bdc288872b11160ad42f8823d0e36057c08980a1152e29a453b8bff119a2c3c46a8a8c812b0254104807b1936184c3ca85970bd6164c0b08025158a429a4fdc56912d312442ac8b2492cf27ec5168a91150e28545218b3b1ced01ee04a877b0412025403d89638d6a2fc43c489539b5a100c0ea407b812a1dfc104809500f61afc35d8325952e2a9454683250faa2eda460c17b145114ce6eb858080f701ec5f844cf9436295c5008ca91b4d01ee10480950a6601ec35f84cf152e1d4e3a988c112a501ee03d8a968a670254299820892a70c9454248c18faa44f45bc47538a663fa454683258caa29dc52b8ca914d2291c738845f0922156463b8b251c5222e445b88c10be623fc58787ff0cce27fc34483251e7514ce4468aa480f70254104888d0a662a6403d86c5911a1f541a5902e8a670254104888d099e3fa43a9807b94661b145238a01151a01ec1c5c2cb12ee26b44d38caf06720e241c588831102248414d889d205a325203dca8d0dba195437186e1195e230c19c83d910fe220c4428881070a0e2c47f8af711ee22743da896920ee260c615807b0be6203c2998e268ea728b454386550ea522363e9907b15b2408a252d0210f6508262528a97012a1dec04a888d0d6a08245f8488d812a1dfc1048095111a1afc3bd8bf08b47168c632488d894a223455548d598da295a446c209111a28cc5468fcf0caa2a9436f89771392286c53b8a571f0212444a08b9d121a210c5c789ff0ae615d438e8afb157218cc2d7418987b60622237c33512c5009e013825700ea3cda20ac51f0e310fde5348a7711aa2792104c0950ef6025410486b5111a1dfc1fb84150696415a20ac209182e254c04a878f1f7a44ca119c1fd1ff619f2104c0950ef634344a98a9f012a0d3c35f888d0412089482a80250bd211bc38c85911ff5082604a86bf0efe0d3c44685e31a9a082448c81ed138e1e3c2c98611200e40e4788823312ce10541e842099e1a030c10490069a9b24fc27984a69a1b02543bd8d0c9a7f00ec03691389a1b254c54f888d0d8a0254686802508ea1c6414887911e21343644684cf012a1b142e38e050b26)) (q (ReplayFast.packedGroup 6 0x1e400d4e03877e3fe26f4c6f51141177e2b585de9bcf0ca406e80db211d079e77c81e69b530d046d44b41969e3b422b6c079168102a62b680a892632f344984c5587f63152683cd0700b9365e0a18fd69ac715a46b14d3f8682365a221c033088525460118d3e8f8325443e0401b80363a826ebc05b200537463038ef4898f18ec26346d187d21b42251c05b0945369e2fa8fcc9ab318547b74d3d80ae447a68bc73722c1344668b8aee99971f446654d058c26164a091c07302451f1e3e3904c99d3112c7754cc385263c12108c80f101a2ad410887e69937236c31980dd1b212b3e17786051aae315a3f7c3531e3d139e2b48bd10c96194c31981ae8313389423241778df619e2096c4ab159e05dc06880950bae25c44d289c31526299453a8a17148a15a4177838702a22fb464c84e70caa196c32e8a890df619e433b81d308a20c2c438887910e622245cc8b2f1136161428380ab0fde2104096818921b9326605986071b3d2fb68658a16968306943238c9a904318cc2c4c1a50c9d084638f82110d15139e1c382ef14ca29d42eb82a30df619e433b81d308a211dc1858879165e300c2f98dc085472a841c382ef14ca29d42b48a93138626944b88a8906d602ac186887710e221e44398aed15ee2e64597889b1626161428384e716121b8c151858889cf0794332829b0b110dae1c3856906d621dc438887910e62bb457b8b99165e226c8a58b131a6e141c371880d10320a8e38f82a30d150dae1c382ef0ad20c3464c81e503ba453c27386e10c060daa273c387101a203c5e287e70926208444e850709ce244434686890546207e38e8ab489cf229440f85a90c62139a410c493173a24344108b1309cd05de0688a2f01a2175c4b889a51526299453a8a17154e0b4c2b482ef1d4a18144a0893b128a32444688d8d111223dc220856f0b06195432e87f30fde00140598867108222c423280510a0a0a84329817702592b3e0688acf15c305443638aa8959f0344517815105a303441688a6487f71bcc17542d1942e0bbc04a8a9314ea2a9c2b486051d4a32444a084511b1a19546f68a8882a32a6c068c77f01a1043e37d86771bae19e2068c77b1eb2043c068809514ee29a454b8977135a272455282d1064a2a3432a815107ee295c303860309223eb422f8c770c6218cc45c88b711fe2c3c585866713fe3a046364151812a03447ac82d1064a3fac087877b095605441a8896915b21eac3d3831b063202ec14181f122a10c9637d8eef0cf105463bd89e501a23d640878aa5195229a453b8fe901f72a3452381ad139225dc5198e7117d60cec06c887f110a22045918837113a34dc07d8151081a0d146ac42d18ef603447ac8fe9021e02545f883fb004e0b4437d8b4085a31dec087809501a23d647f48bf107f60c94013c0270df619dc33c847703f22b646e0402786b217340238cd11fd225a430b861915b21eac3d382d1221614f401384df079e1b624b4c5cd0bd23edc6d348eb83f61072269c1fd0cf10fee53483dd14650fde53483f715490f7653b8977135a27244f28a1b148e0f7455243f7951a29dc54b8ca912d2295a087c77b01a202543e983fb0b46041637a87d30f623d2c56c828515a22b843bf828b1a2212a43b48727051e3f0c1fb8cd10b9a087c3cd84db020a043c36c81d10bca027c01143f78fa63d2c37a87b115b222347e78ae10efe0a2c14783850be628cc0bd877107ee1e6c269824c87f7034444687d30ef6025447583fb15c22b3c51943fb8fa60fea570c6170c322b645b787b105162902567ccd102f523ae3bf88ea94831dc4688856291d703444468fcf0ef62eec5198e711776223447543f786620fdc50d4a139bc22d6c68548eb94c2284c5208387159e29c22d1c4030e0a0f52068c77f01a113f608481fb049a092416b8220881f33a420740d18ef62aac3bd80d114ed13ae2ba8bec821307d478940d1812a03442d184fd06961dec2758401152e28cc6548a69154a181454f810913ca2b8449488eb1282234463584511f7a19dc37e906c91d71e8c3cf83850dba0c6c18c8677017607f40fa847711d52b8617a8a690c0a27244d68977152e428c52b86310c6615642488d3c82130bd44e489ad12ee0364052887f1ffa28041078108814b18145918b3d11c22ffc4ab865b0cba02943f344eb812a03442d184fd06961dec275823d0e12189c28d8676883f107c12547fd8ffa315a515ca9714562a7a567c9df01620cdc57044fd959e1dec519877b14ee1dec54b80d109fa1dec54f8fcf0b460254515c17b044632a44bb89ad14d2286c552860518ae250446888bb1086320c5e98bff0ade196c32e845113ca02843f38677100631f402081b51406295c2ac911a940717347ea44fd8b46034404a877b09fa3f3c37986770cf2074c6e88a2b175e05ec4e88a211462425c501833716552ebe3ec8db705c613143b84a2b8b9a354a27eca2b012a03442d1877b0fb213f41ab8d530b9a2ebc171817a975f130c2f485eb21ca2ebc33b8d650e121dbc68282bb0e8113f60bd87d905c60d5426185e90bd62ebc66184fd086e19dc0b187089ba3379c5834d9b83f60d3c7894cb58cf2074c61f4b078de619dc33c90e51bd1168e2d18ace92b33e2460143dd870e0bbc2b481ad01620d046cd8bc71b3e0f741ed887110f221cc5cc88f71136) (q (ReplayFast.packedGroup 6 0xa6408381b10ef619543b98a8d14ee034431486c480ff28044f28c9b041e0cf406c807e8d8b0d2c35686c51a9e37ec54f46c58c0a1b141c2831b0142160c2a4c8cd1732326a0d8c77b0caa0d2c0688a6114ba1bcc1fd86ad0cee19046fd8477033a40e40d842998eae041c3bd8a3305461dec555877b14ee1dec06882990c5223e453485490d661d4e8518aa48a9315a430282f51f8e2e8c29942998ef628cc3bd8a7705461dec555875301a21dec4bf83ff0c82152429d854519aa1f641a5862905321ab41ee879b1a261d9c170870708fa209a14cccd50ad21dec068862905321ae417a8ba70922295a14cccd50ea603443bd897f07fe19042a4853b0a8a1f641a5862907ba1e6c689876705c2209c6a78e0311160a62413cf090d8a14741c28cc100b91d4e66a87d90ef60a8c1a580d1033a066c0c88431086a0e1453b8aab05c6034431485690d8a353c026860502261e8c0508bca8d8b15a430287a312820e2e5ce8c9a85472ee47f486c482ab0bd480641078ef6286a07dc75714a603ec32a808f0ef6286c0aa810715190556068862914d229dc52380891555041660480a511b5022632e865b0caa1dcc1c686050f4625044a288d1173a23dc6358b4f17fe33ec67a8d910c9602240aa84ac81f7023c07d8a9714be28fc51480d10c5229bc50882fb152a1f2c7f58a8e81f7294c3bd8a77011e33543bd8a1b020a03ec083c963064a2a7a07dc0fb011e034466a82a30ef6286c082898112fe2a345528a4714022a7c1c586dd1db2345207dc08f19aa0a8c3bd8a1b020a03ec1a780d112fe258c0fd81090442091c774831881f7023c0688cd505461dec50d8105154a1d4c2b484ab16ae03ec4f2410585461dec0688629020a041c5ab8e5c8ffb30246108bea85fb2c8c59e88e118322bd217dc6050ad2216c4a0894511a22e7442188f7169e31ac5ff8cf501f20bf417d8ecf0c9e1f9c0d68827016910fe6208c28854703443bd82a3111a286a151c629020e1ae455582a305ea29dc2b48843104a25044668e9119061b747958a8c8547197c302843e820f29dc17a87fc820b279453b856901cf0bd46ea408f820a28bc5498a7514ca039c2eb82a30caa2a2454d8107080235dc4bf808f0df62eec50e90bd1db23eaa6bbca890ad228bc4b8862905fe30cc553860506ba3804712894099cf1cdc3e882db0de636ac62a4107820a2a4c1518a9b0caa2a2451782ef14ca29d42b489a5138625c40738629148a2aa41c3863b0c7a329c39b8297020e1bec3ee8edf15b2412c6f489231542021c86583d91186339c44c88711d4e1f9461f4107945e041c55342a3820a28bc53282a3155222cc53a8569159e2a9a151c10514ca29d42b48a2f1526270c4b880e70c5229145548387159e18ec31e8ca7154e0a5c1518a9b0e6e1bec3ee8edf2096248c04383d919ce21c461f81d302ee3e7433e4ce795922e6474c8ef30b52084c16042a3820a299453a8a2f148a039c2eb8aa90ad22b3c55390670c52374486582a28e771cec4f24a2b9aee2a3250ac13902e51ff62b4884b114a33ec52b410f81461e6a082c0e71c3e1d5c3bd8105192228cc3bd8a770ef6041432a8a1505fe05ec53487750c52043c5ab8a2b0ff9043e17f817b021e28ae35a8aab05fe28aa50ac2ff19ce1ae450a4ce7977618a417f87fd0d5a28561ee817a8ffb2a2c8129165072620021eec7d906aa0b8c6898641033a339a087ca8b204a1ff44ee41058ef628cc3bd8a770ef60bfc082817b14d2195450a83dd16ae2a3435a810f153d285653486290caa041c55541058ef6195417f8a150a9e328c86086bb0209285617f817b0d7628545ab8df51519285617f8a1499232ee47f48ca2820f1dcc17f8605020e32447008941004238964688b9d088616a2042c76f010a1da270fc75701ce1dec53b877b146633542b4877b0c520bfc1778e1f11c2236c67d817b16ae295a70fc2ef0ad2238446d8c9a9a9f0d5c2e68e929a672f4c4f24c9b98122792422c00d002221125c4cebb12992d5e2e680470d7e349c320819b032232c21eec2ff07b92b8639d8b5715cd2116007892a8d830ccc61f830d03ba353a2d1ca4b070e1b022a7c7d30d5a168a273c56f22950b4628c80cc82b3348432841518ae6124c5d3412d89ba3f4426f40e781a229945178a9314ea01ec17f85d702a219545448a9b01ce1004047879d18661bec0bb8ae102f619dc23b81f915b2427a047c9a5138625c455386050726197432d86550ad21e8c4a0893b128a23445ce888911ee31ac1b5856f0fce1fb43f48845115620fc2738505088611942d6854f011e41fc5c440e781a22a4c0a88a9b0caa28bc4d289c312e229d4532807b05fe175c0968a4514aa2b843ce860505a2039c550415181a22994517815902a10dae05986070b05056653a85691526270c4b88acf154e448447e88cd02b234cc4858aa918662a241b58b0b9a6e1f044078d7513f702cc2c148b391662a6a1b5c569134a270c46d8c9b16260dac55a47c18dc60794584436b8e3e0854345415994ea15a45678aa717762a820a8c0d114ea29942b48a2f159e03445498a75145e0bfc0968a550922175c5228a650ad226944e1897100f62a9c3e08aa102a22b8422f8c7713f622e447f8b23161616140558159060e0daa570caa7021e2a223e0c0d115c101e609f87c08037) (ReplayFast.packedGroup 6 0xe3e486838f1102083c74c868f1de60f7c16044038a9e2a92152c6b50b9a334402387df09be1d7433b42339d8627920e5c1cb0441083636e8cb483531f2c6d68403202d035e3bd8a1b0ef62a3406b81878ef6291a096c1a90c9d035e3bd80d714ed03ee35f80470b9a04b44b440d78ef62a5c3418cd50ef608cc03d80fb030e12ac32a8569094a25dc4e48a01067e0b2c152889d11e6247c54f80d70c6218cc106871f156a181c37086e30e8a35d4805880e8c0f0b2c19f86550ad230d464a88fd120a190c3238825165e104c1808bfe841b0b2c19f864d0e9e1b74323841308220e141eb87b5198e454c56c40d7867e0b2c15288f303c619542b484a51ba2035c38f871d041a30d45da87c10e8a203c84d8650841b23f44838b9910ba16a4343822681af374419f82cb054a247c0f186550ad212943268d7d0e9e31fc37185530926203c40688050c0e215c46d890b041a08b46c88ab501ae010a303c8e11c8e2f3a152c1e30caa15a4252890111a2216443a8bb516822c2c11680b11ea103ee66a86830ef603ec0c3c6550ad212944bb89c914ae3eb40c386310c6622e445b88ff16462c3c58589ff054a31b20c3c49118ed03ee66a868301f61dec11984ab0c8a2274479891f153e009c11186550ad212944bb89c913ca02c41a081ad0d2218c431981870e3e2ad440c8803008a03f441988ff16462c2a0c3c631035a0d0432a8569094a35f40c386e30d8a181c1cd8eb28d8b18cc31881ad068202c4406880f1032201416180450e9e03f43218ae51065061e1a0874b0e9a190c16181868d23279406c8bf91c5e3642322c4ab044619542b484a512022dcc54f8027139219144f2468381f61dec55240278d7e2d5c013464d9cae30d2057c1ad1042348405788e517fd061e0d680b119e2193c4198bf901fa061c824464591a220d443a8da88b4f0b0c3a644a5806600bc01889ca881f45143d74233820e03ec3bd823315550f8e1fa832e846f08dc0a18e9a865f0504240806f0c7a31d414cc4f9003108de39b82631a2e13e436d4233952e29a44d689c91952291c5468aa50c0a0e7436f87a51282240446886910f522d520d8c90d11020bb474c88430ae615d416087ed0d121c7440e40fb80f603ec3e9870d1e0103ee3bd8a1b0ef62aac3bd8a97148e2a3432a80fa82ab090c18540fb94d218146548bc921de2502068c4f721f2222a054c4f904ca01a2052c65502a9023e35a8e5880f7034455480fb01a2023c50b8a75145e06c46198a9304662a6c11b8aa10cba196c3ba8aa714ca15a44d289c312e202a4314863300f604144fe820f014a278c14c832510fe236c19785ad07c60d2408443e392e2270c51783e30582021c4948922864b18145918b3d1e5231aa14cc6330c6218142d380db1a721f9c4a08956814b083c2b4833d01b2029443f832a820b0d1c7fe40a98eea181432f8401134a270c4b88c2314aa04144f180a906920a644fe40a98eea041432e865b0c0a083c19288db11c62e7459e888711e632141ca879f0c96350c3728553065e02a483f43258c0a308c32e865b0ad216ac2d480db0d061f9c45589571282250c4688921031231aa082c56902090a6635b8ffc846f1f4439183fb22b2339c845423394ca28bc0d88c33154e18142b48a93134a270c4b882f511c2209429988db11e2242c466893b08a2160c050823315421ac43d1839512961b941c2880f20fa27f45898e27185508ce5178a650ad20bd4470887f152608cc314807b0cf619dc0fd81fd0e0e27f481c847d041e0c6c4f1833117b908ce2b482f511c2236c0738cfb13c629541a486af046619dc383847c83632a4c45982f5151219545328569154e181447088250a6621fc48588cd08be160c52a80a105321f440d889fd041e1a2c38d82370692380c18e831b1eea0aae56a8a9a8363299455386050ad20bd441288cd0b0602841a386bd05c61d640d884c30ac218a46764299954e3f2c55041b18ad20bd441288cd0b060284299845111c223c446d8ba701ce364424389e301a6011c66b84d90342153432640fb81a203ec554419183f6042412440fb81a2023c50b8a9314ea03ec32a8a891536064437d8eef064a305c33e4191952619545448a45145e299455386050112216c314894100f623444408c6b1b86114455689fc81f703440478a1701f62a9c0c889530532329c3de8a9b0df606c468a429981a2023c50b80fb154e064403d8325153509261268249055608820edc1ad06762fac43e8ecc8363178456c87a721fd0646068808f142e299407d8aa71512291453a81910c5201ec3148569145e0bd41ec884b0ef22cbc44387ff1b862fac4fe89e3069a2a6c0d880a1018a160c2c28ac50be6191422f87b514aa0e1418b8047081d06c67f5831b0f56076a0c8c0d1011e285c5328a2f01f62a9c0c88a891542291454989a5138625c40d88a7483b70c6c66481d4836315a417a884b104605445d38b2f114a23dc5768af7092a34dc6c88ecf01ba036c57d82111e9e1b8c38f8b0903b60b020c8c7cd20f62b6425288a081f703445328a2f148a181442d894105ea3632068c75701f6023c14c8c910ef62aac04780fb0532041c0d8877b0caa06440688a2683231dec47c80d181a218a43a9898112fe0d2c3598109153e3ff44b5899b1a06190481c819d032210b20d8c08f01f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x642f9862907520e1478a851b127e121c2d488db167a09e63d18aaa84bf00441fe888b00b242920d4c77b035108b611b800f217e0cba10fc1431e2a0c54278809f132217c20e0cf7504020a3c79c4189876e06248a3903500d607020d4c09700f600240d48265045a188c0e8825f043e0adc15c871484bf01ec20e83b3076a330c56a8981206d08b603d8009012e06a4116826503a607b40f89129210a1b7420a8513160a26042f681411d3a331c1c28aab0f4225044808a9716122a32116c26500260edc78d89c7070204ec562819708ae44a20d4c07b001206a412f827906320c7c1a88d4d07020df412e826307fa08b403880691fca1cfc05f82a58e56017213ccf15076613c41168919028609042f88a1d2179097e03d825f04023dd4148828f08ae0dea12fc07b069e07dc11689190286090487b8233143a190485e83a909e23c52120c719082a2c0a119c143206e152c2f8837309e243f2116c4f9045a1c6420a851d1e7a37744cb8640845b13e4624873d056a3b647da41a9876e3fac0d4820d8f1a0c620e0c06907f906a60d482010522115c81a41a983ee062656c8b7d0e02341a04bc77b012d061e3838b7a81533c5402e813b0229025e54f807b0012025c05486ad07f6181c37983c30cf207d40fe8187214a3c5402e82ad07fa0ea403480bf1b2d061e27884710a36268a054c00900f6035c07e90a507ae04bc0548331152e291c55289e514020364107834516b60cb2054cf15214a3c5c18d81fd1a9a421402e826302de02fc1fe80a90bdd04be1a880d481fb1bf427882b5217a312476c84e90be2050c86440d78d6a366a06acf151e2e0c6c0fe80c500b902be3598cda812f254c1db81a900fe025c3d386170c322b643aa81971e2e050c79c879716a209546e9867e812f0edc5be8b430e1e1c4409d908516a233e412f8af107f901fe37d8755004f19f4012867880131dec53b8757030e1dec004400b917a36d440e400999aa01ec06b80090016009c03f8a1b154a0e743568ea31282234443a8c6b1f1230fa03fc07b01ae00240058aaa804f15a438f871d1556286c4bb89ad13920e74302802711a221d4440836b18d615bc2288c3f1d32074c55a867b0d661ad452b8a010c1a114c7ff40278c0a0e744e489ad12ee23cc4a088211ad22ad417683330dce1b9464c880e801706a42a7871b0cbe2a7c515800b0da61b54872825d04ca2b6a004c009030d002e37d81a90d6605dc33b847712f6405c77340098ef6286c06b800b19aa00244a0891f004e013c20185590e9e0b2c500402799aa00244a080d700fe2aac3028d6914ae1b74359802680ff002c0048cd501ae01ec2018a01059626b44bb8a5706660bb448f88f3113a15a4602874f012e279403f81ad0c8601147a980ae812f247c165874f180a1b7444e833317b61acc077867708a211dc80b87b515b2025c1378647008a104c1cd8d20812f247c165874f0aae30146b8820f0666374406a8c03119a234c5878ac90ff6062444a8f651942025a06ac6dd11e622742f986490f6a0e143a4400b8ef6002a022c3df05861042005c00b1435009e1ce86790cee11440e98c6b165230fa005c0d719aa00244a0891f004e1dec35a800b119a2c3c022400b8ad20dac24884ab0d6a01144888913162e22944438d5119f63a64318800b0a9e013e7518aaa801727244d68977154a10ec0054045939225dc24881890d1e011467d82411979011646d88df064a2aac2a78aa50ab241aa013ccd501ae1ad40048941123e01143bd804f11ae21ec52b802715560e74302820d1ad1009e2a78027153d013e06b8cd50012247c022877b0d6a15a452b85cd01aa2aac2a7804e81ab1e746358451054901de6688a56808b088c2b4877b13ca02c41a081ad00ee233446b8b0f173220e443d818919ea25845fc80fd01aa011440187e70cba0bc434581c1185901de4f281ad068202c4111865f00ee237c4718af710720624097407784662d3c111865f13ca02c41a081ad17a62d243018451071e08b4488883701fa01dc0228687100a03e46ba864304f22a92116c1ad068202c4111865f03121a1c23280fd116220cc429887304590e3e2a78607153908b61a082ed112a2f1c616839903d100260c3877b0012286a097cbd3169203f43018686809f013c2288c030b0a17cc050812e809f011c71e84df0a722f040664009921a062466a877b173a22ec46880d700f60d942eb8b4f0012013c2488cfb19ee26e4120868e8313124c6df40979006203402181df0459013e2b48b9d19ea23445a7836b1102197c1768e99009e180c04b8585015628044e4838e809f15a45ce8cf511a22d3c48685810ade1934341804f071e2802004ccd511a22d3c4868b9d117606242488cfb171e33dc4dc868f0c6200220c4c0d719aa19143bd807b0d220d942b48b9d19ea23445a7836b1102197c2eb82ed1d3206242f98603012e16140508a57025f0d640238b570b9a17ac04e8118812f243444a85690c9a15fc23284ad1156036c04b883b025d062648688950ad22e7467a88d1169e197c2c0856f17fe19340c480a10342280c52b4691906a2794058834122c51a1e022880b08c906263f388ab095a06242ab8c5d12491a0e32f88950959193624984410d11191666a877b01ae19142018aaa8c8b23446358451153e2a94303c6ad1bd9) (ReplayFast.packedGroup 6 0x33fc869814b15da19a40f284ea8c9329142a686490ed6410415f89fd1752104a405c615200e18442f08cff0ac61dc636b82810ed51836887860d00d51c9e154876a8c1b1c9c2cd401b8ef618dc3c0863b094e18a48718971138629546538a9314ea2a8411b87370922156451787a9097612cc2288771154e396c111801b00ca09b200dc2f5148a0f6455389c312e2285c70090cb0c12182c405880f0036201430680d90081202e1ca8eb51d091ea624888b7161e2e644c28bcd1c3a16bc38e911c8ee3184c73e8d05127e424c2ea84f1017a031c0358ac520111d7624880d917c2390467b87730eee15d438e868d15d60f8455c4755942e43746a48d1c8ea70b7c0fb824c8e93456c62c8b108e8b07cc33c47418f9e1122392c2d50e490a8e2cd85930baa031c151472d8e5a1f4416d80848e7f0d347fe473b95422a245c98aa68cdf19bc01247338f9a41d2237ca89154e27f4517846f142d1cae06183b28e4f232c2c947258ac61daa206c1ab08190ece01a83b305060e02322caa30c8a290a38ac58d013d1a1e3438f26888f111c12f42e9873a0ba2386c39d1ad20bb41998e088e130b0406c8e6915723d9237cc0a11c551b464808b548d8b18ec39a90e08d23003400880228d0f06e40b3868382d6165a33fc65505da2f9c0f1873289d720340ee84ea840b2ac4803914883533404461820481f706a46f180fa8c9b02f42cc464792822cf45ce8f7d183d19164f08a73145a190e6d78f6a8c4f30bc328462385da183230cc34f222918361948b5b20a110262a787770811138e5758b5b09c517b651f89d3147228d42a789ea8b9f3e34514458598962e3a2bfc54f09221dcc5f0454f8922083c19e80d91ef22f9a2a5c4f91f8113ce2f885e902ca13ca29cca7121ce0dca26fc5170199130e53b8a1b1a162792240ca691a6629da238c25d0df21b5220fc07300e20ff20dec2b51b2d067e3be80ae81d303a40de819e883b2f44505441585da283a208ca57143628044f28d991519103e35f83591da9100e2488e8a87ef195464543dd94da293c5418add13e90b96172828105160dea14cc07105321d021dac0a314350ea65348a770e76286a1c7c167086d0cbe025824c862b0bb47c342eb8cf60a4433b42e985da0ccc0544299853205042a5848100d10a66037807105310b0e110824a856b448c1c042af8ee21d9c15782e4855b0e1433542a38e1219da12fc4dd09b614540664233947a32bc4fa421f8d6a0d3c0c841a99b0e0ba2057c77f015d03f6199833913cd03ee157824a81a3453420740af8ef6002453b40a99c121e8a004c77b152e29a42b480fb00120d2c03d83ab063602bc3ec86d1177a02a406881a9070235346a78a8501fa295a0d4cd231ee903461d58bbd0382034410086f922a503f632a85ce81f71dec54f8a9714d215a405780a900122eec03d8aab0c0a03445468655143628040f1833505da133c5958d4f13c903465dd87d905c61aec1aa83dd09863cf406890370bd61be41d68141224902be3bd80af00120d2c03d83ab0636028405482a301f629a45418a91152a385436f8f8b17fd03ee0548009015e29a41a5807b07560c6c0508bbd03a603ec3028bff11a62bb45468b55154903ee00480af05462aaa057c77b153e1dec05480091fd229a455586050ad201ec1b28a1b152e2a3487d8977135a272455283f705da195436f80af13ca02c419b8ae717a62b4c6cf86310c66234c23083a507460a6c40d40af96ae3ee407d40a9801201ec5dc80af177a0eac1a581f503fa03f435687d90ef61b440d481150152050c3838bc10cee1d9c238806d0e8106a60fe81f507f6181c37981a9123208cc89240fd8ef6002403d80af177a07f41a583ab06362a7c1d580fd2142017439c83eb07d205bc82784f70bdd02be3bd8009015e01ec54f86ad17720fec30386f3078619e410f8b07126a353c0c3846d20363ce415682b5108a097c49542b58ad21bcc33c81d30c0a286c50089e505da35ca156cfa9124e097e1f590ea843f1f6435682e3175e35943b840af8ef62a7c3bd8a69152e002403d80fd20364284057821f0ad2002403d83d707d60fa450d8977135a27245528a01209e18141768335041e148c1938c6510fe250459188e10f3e30c448a856f0cb6197456640af843e01ec0048bb9055a03f480d90a107d60fa41108a1b015e413c314825e855b09940f782b5055a188a12fc4f704bd0ad637e9106855b31f480d8fe284bf17a42f8813b0c4d02be1aa86b50c0a1d4c57389e5015e011c20f421f80122ee455540098ef6002453b41a988e20ab485240098ef6002204bc2f90fd9002654f807b001206a40e0877b012d070613282b5210e1c940078141070244ac78a4097801206a4446809700f60ad4197825f02860bac0e08071056e0b0c05f83150f1a087c3c8914706fa0b9454c8fe4862b0ad4175807102860adc16180a11e2e0c642788385062a3cca1b9c56917350cbe03d800903520ad4446834f21e6097c0a182eb00e20adc11982c3083a3c5c05083850dee13c470583158be629a45ff88d1128209e2175c14307fa00344be837d19860baa119c14300e20adc16183171e720ea411942c38286027c4c88d96856f02ec070809e84bf01ec00481a9056a2464654825e856b1c9c131908684bf13e400481a9111a01ec12f80711bba)) (q (ReplayFast.packedGroup 6 0xd8404a82eb02fe18448718167045a417400d85bb06c20a24066877b0f0203ac309900704de17cc84584070e3611bc0198487127e05340348223037e25c44e18aa1142e28bc5448aa7152629d44f1835d0726195436f894112860cdc7988c8d19760a6c43a81b1072214143f5446f95122a9c549835d0caa3cd2203c77b02fe17cc309816701d60d84871828921161e0430880cd200e006c88484a900d2053412d81eb03a2081c50b8aa714ea278c1ae833701b23d821fdc8811ec90d863bd90e302ce05fc075861304af1b14306422d82ce05fc07590e30f02184c308801b0ef6172411680951fce0a243c18256851301c427b8fc084af02540668f23008e11bc550422da1c6006c362822d07c60fea075d0e30f021844803801b00e601bc11b8737019a02544ad828904ae00543c1893901d612a42f2871509a9095e871807300de08dc144809504ae1cdc00d877b0a96417403585bb0fba12a4148828d029a33cc10b83ef06be091a144c095003617242cc84d5017a152c3c184a882ff059c871801b0ef62b0c79e85e90bd613c40bf912d0bc63c3470b859b00ba028414483610ec601a43c081f104b642a46d0846686c31dec0a0908a851301bc11b814482ff059c0bf801a82cf1dec0b390e3194e019639b806482cf158c31b90e300361e040b3912d0bc63c342cd909309f213c47db828900ba101c871801b0ef60534653824180d6095c857423b80b2015c4af871909f242ea0b3c77b194e1e042b1859b2126438c27884f9098e006c3bd87b90f8a09040b380c1047601720b3c59b0b2617242428ec900d6059c2ba8361086242ca2bac6b7205509063e287b921c61cdc31b87810ac6166c84982891f6e13c427c80a10036164c2e484c70c7a18ec3bd814d0482119c06082d71356017421982931dbd09062c985c90b363764242806b00ae09043ee4563a1c61dec284c237194d131e31b90e300361dec6828e7d0b921174050838d08cf28bc5228a7503b6278a22ec7b901a1108e1a98d1a82ff450c0bf43fb802225421f2c3f5028239821b8c1ad06763b32144c44d131909b628485050c95057e24e844e829b1b0c02484d8826b17242ca40f3884610a4793401ba1c603cc3918781003619cc04a81350de60fec6b286d50cf21dac1548ee4826b1dec871801b01e61b1c55387230ce628bc3c08095151204d403884eb051217cc30a90070c22285c1ae8cff0ac625043b3876b10ea1f4416f8a45129a27f209ac77b21c6006c07987230ce61e0404a81350c2a401c3088cff098e1c948454135a1c6006c339846681e71dec3398a2f0f02006c04a90e301e6053409a85f30c2a401c3098c7d154e19e40e981fd03f2285c1f289fc826b3cf42f485eb09e204d409f805d18fa1d14491414d81e605d43bd8a55154215643c08a930ce628bc4e189a512e22a2432a815f0be6401c309826f154e1b7c798873b0f3e323422e893b128a1c7438f888911ee2ad4430880f0ca60bd46e38397029a0dc20afc7810ef62a4c544865501e6295455085590ce628bc00d90e31e7a17a43c1905514ea09b42488a1705de057c38d86cd158e31b436f890b12222a9c4398b171cfa1ed425980a1070a362a0afd0e300363cf43bd85eb027e248c2f484f1026a017412d878100e21e0c136806f0ce6057c0ca91030f922b547fa828d05221f8c216817f06a642a2079d0e301e62b0c39a876d200d03ce87185750ef6295455085590f022a4c845878314ea129c248894901e61854803823b98fa3b7a079c781003619cc04a90e30ef6422c39b8d0301e62a9c5178a550bd61d8c11d84510b5e1b742598a17190e3e022bac7810ef62a4c544865514aa2a842ac8673145e006c04a89c312e2438c3c18a75092203cc2338aa70be61b7c7988585096a1e7c17a84550e3a18cc4a08fc7121a15d47a146738036438c324c77b21ae08dc36282a30c1b0f8c84545af847631f433a813905790a2603884eb0c2a401c3088cff1b26158c3b5828105160a245688c3b00d113ce6c9807309ee13cc03686d701863b946aa44eb9e7a17a42f584f1026a33fc88144679e7a41543b1440783fa360a1cac135158a1edc88142a38c261c0c65942978a1212ca079c6131c6e3cf482a847b1b8205da00dc01b0c761e043bd8ca701e62a84118872c81e71dec52a85590f022a4c8718ca7046e28bc31b8a7509220a5c00d838d154e270c4d28971080218a42bd8395096603cc2288a1704da17cc80385e1054612d21cac8b9116e22f459e8b99130a23d44ab85af0e3a253c32840f385de05442ac8e010c16182424884b309760e544a0893b128a2e744c288f70b5e1c740794395872a3e0440886df115e119a0a8c65b02a10e363e78d4085471b7487f40f38ca205e4079881280371dec871863b00361c8c3c08231194e2a4c2978a2f0e662a9c40586370c7a18a4151826d08a213ac1bb838d0f7231521c6c22508fe1b5c28a8726854708c45498a5514ea124451784a7142e0a8c2288a2f142e0bbc522838d1526295411884eb06ee183443b889f11ea250c1ae86490966194445c88ff0ce61d2420387608ce7114423f86730a2a4102306c8bd096615343b582a90da913ae36e86f321a62a245768fba85470bbc52a8a750922270c4d28971127e0a8c5448655174e183436e84eb21a62bb45f744eb8dba) (ReplayFast.packedGroup 6 0x1542f5811f21c63cf40128ccb046e01bc00d87330ef628bc5538a4507b2059c04f40558ef6006c012807921c6015407d8ca682170b843b440fb804a1f4400d90cd0e460b6c1f7817f0ede1854770859b098a165a02ac77b194e438c01280fb21c608dc02a877b0036009403c90cd0e4644b43dc817f0196178c2cb84c50ede32ac15f83630f020c6c1c28a2f148a2a4c49989fc80cb33fc02e82d519b90156871802500ca015407dd0070bc234f2032c77b194d0156012801b0ef601e487190cd0e4605340bf8d59004a438c391801b219a1dec03c814d02fe1ccc07d83cd00aa11ac23c863d03760d7c085878100d6443c36e806519560b6410b84c9049505fe67f805d05aa1da20a6c7bf004a1ccc07d83cd0036015423584790c7a18ec31b90e30e461dec0a68167037628bc53a817f0216248c3c0910f04c233cc36e806482ff006c012846b02ce1dec4f18a450e4633fc66e85970142076a0b3cf1d1ab2449c035414da19a1d7c16a910f00ba01ac6ac81bb021501563bd802521c6015480385e11a7a329a09fccff0d31042e09c89b280ab042c07d86370ef60152085d143003503ee3bd80250a5e438a075c433021610ba011c01b0ef63c5401a83b307ca0c6c0fb81f1028606e41b18023006e3bb2074c0471dd9039650b8a2f154e29144f1835d1d6a378204fca4505a61d544f14083850e1daa03cc6a30461019650b8a2f151229145498c9f13f901560a6859a804b438c00d877b01d611e423a802500ca1e0404180c301d205fc04a80fb00f2059c038813f00aa17ac15b809f0be6162c0728447072201220b3c00d1a321cd4279900680f3006c075847908ea009404190e300ca03a403c80fb83521c62074c0130c26198407d40838ef6006c075847900ca1e04012847508d6438c0b38083036206dc0df83e300d2015402b825b03e21e0c3e190a91b423e140748645023e28bc5448aa7148a1b7c0e141bf81d6009403281b10ef6438c0b3908a836f03ac01280650362438c00d846b08ea020c0b387810ef6422c1f1806900aa1e0c04a805704b607c456a8319063e0744854858f046a111a0d8d0e3003611ac23a808302ce11e403782370e6e01ac3ee871905260a4415e831f0b2217aa041c01b0ef6184c3a090b903aa44b456280830196051618f831b03da0d8a032c025003603ac23a90e30c6e18ec31e80650186003439b81451e3a264404f85e70272017469581a985260a4461d4145a00e178412b8d2a81f7030c00d8613071a42e40ea8f1d0376285456240658ef6329c871801b01d611ac23a802501f618f431d84790ef61cdc03587dd00ca1c641468293052208ec3dc87c51e2244b4120831f036e10cc61c40fb8f723faa012c77b01d6114400d8479028a1e04871802502fe03ea03cc0791dbe2ac20bfc237045905160bf80250036438c3bd86130bd61d046888f1d013638442dd814482ff03ac228801b08f2438c31d80250c7a003411b817f0ef61e0407d417fa1c618ec012863d001a08dc31b801b0ef6184c1c68f1d028b285c5178a7513c629141ec8a12804b438c012814502cf1b1414441458ef6006c07584790f021144871814502ce0f8c07dcaa115122a9c36f80fa80ab01545584167828a1dec00d80eb08f21e04235845121c605fc491800f04c21cdc0b386d482ff08dc8454145803603ac012847508d6438c30984490bd60e5401286130e8217ac0758781003611d423c845121c61dec0a28057027635640b182050f6a1b742dd8a17145e2a245498fd302fd051602e82a30289019631e863b00ca003a012c77b21c603ac228801b08f211ac3c080250a1218f431d8ca70e6e01ac3ee81678dba03ee50b8a2f15122a9c5498bb11f7500963bd86370036438c075878108f218f431d8613071a1174012816706be05342cb84cd03621ef439b80fb0f663e8c7d08967070a06a20d8c46b08f2114450b8a2f15122a4c4918a450fba0f6436e817f9eae42520b3c77b0c6e03ac01290e308ba0e3400d84cb1c2205360508466804b184c00d90e308d61e0431e863b0c6e17246ac8ac50f5e00943de84470fba008a075d0e300361dec0b3817f0be6401c30886130f0203ac70281b1002a030c2cc85bb037e025417582570722053439a84f2829b0334254814c8723030c0fb875918760e145178aa713c6291468687a284af330c80041bf846e1b146cb41b18f06006c0758e0521c6059c0bf87810c26184480385f30ef606c404a828905d603340df908b04ae1c6c20384d50b1a0e42203c48715422a245538a9307f71b7c32a8afe87230bac49f84d9029a01a40fb825b063a08d40e8436195162da454a4257a00e18548848069095207c412d84d515aa2f520dfc06f0a9612a4120814c8363184c871877b046e095a075c16702fe03ac87187810c26401c0d8822d012a0bac3c183610ef6438c0b3817f0f02006c0d881bf0c2603ac11680870be61c6c39a846f001a05d44b889c3142e2a9c5498a7513c60d74249849512820cdc06c8ab907f50d863bd90e302ce05fc3c0801b036206fc30980eb045a021c80385f31f9e0d840ba897113862a8450b8a2f15122a9c5498a7513c60d741c986550dbe25044a1893b066e209414d8881173a39442b981dd0e110d86871876d001908b636283e3001906fe2e4864c8363059c0bf8781200e))) (q (q (ReplayFast.packedGroup 6 0x342405080c50132121c25f84c10952113400b8103012a00645a8861e812b025430f83c1086204e63e78aa88207066416c805b00de027468785210dba040c3898abf04ce1b6c38d81390326299209cc8cd11a22c3c4a08c0106c1040e5628a9a8133066416c86bf01a6040c04c846909ae153428b850d0271040e0cc82d90d7e1adc35e80d30206135c2a68fb70a2e04e66878138832704240e785828273299453e8a751d8230bc6d3410381fe005c06983cf0ace343c8888385020504262b5856914d503fe0f683c12131038e011810106a6011c07f807101c606cc27e8f6d0212005c7d3410982020d4c07f81b31a1203140508f6d01c6008c02384fd00e23c8c0c9819901a6026409c824909b6074c0fb8317090e113402e8b8b0a2e1464687837d19121ed465181090ef634bc5348a770ad20dcc0128a30821308bc55340ff801a008c0808353008e032405d80c501fe042404c813909b6126c0764109802e07b40848ba5001e03b424f8fa482730264234903900ba0b7409c402382020d4c02386ab04360b6c71d84a1004602ec3c280ec85b71aac1a98047043204040708199036601a4684849d018a137426d851505b340e4122805c8437086c16b824a85ab128415ec55d09b1040e15e8aa68203040c355810100190af616c8941173a29f47608a7482070d4c0808103063508be5508a7d15262a2453a8b551e5e3b02081c22f0036011c1a982b70206170c2e485cd070a0f041d582bd03a60b5416d82e30fa22eb47f08b5307e22d8a16dca931542299453e8aa715122d543fc8eac85ab1af45498aa114ca2a9c5178a8914ea1b7c16a42d999261e8a16ac2f50caa1ac215ec10106a60c7215bc6b709f90a961a98baa845f173455441cf992617d453f4139858600de039806f05ae092c5b1842c80470d4c0238d0909ba136c0da8515207241a402e400d86a6011c18d81390496109c2128cd11a12170c0e78787008e0d4c18d81390496109408982d71ffa2eac3ac831d03da0b8c20b842719a23db468481cf004638ec2e180ed002a00344c68ebe8047170c070819b0f0e00dc00d87c920de1c6c2438aa71926008a0e7c3530636011c09c824b084a044c2138cd105ae0c740f68759039e38ec07082a5006d073e25086970e622a6a09cc353063a07b418d83ab0eb22eac023822f039e280c68481390f02086c349869520de0af415b83ff1b0e10d42ae87db09b2147466e413986a60c740f68138839f0d4c18e822f03da0c6c3ac8047036610642148cd105aa04642e181cf044201cc15c87870557006c31f87c8839f0d4c18d8429077e33441de83ab039e1a4c15542d5808e040c16a821b0d2a361c2ae84dc85ab088403982b919d6097c2db84a9002a03b209cc35306360ef41d581cf077e280c11082b9055500361a982b706360ef41d58ffd008e0b8c16b8427084a00346688f6d022634242ae85b509b204e428e8ff115350af61a98047006e159466b842504950ade07081b319ad0a9624e906e85270d2c628428d8d660a262e38fe6840b2a042b8820484ef032c1a885cb200a0472135ca57148e2794500877d0efe2a5c4738a770ee61022130c339041e2c0212bca771a5e308a120c56b150108ee1e087d50f6108de0f18c97165a02ac0598e66846b0d3c1da42318d7e366a07bc77705f20bdc2d6810b058100265548a47035a03642cf8a970676002430985c71bde34147088a8d08a211d40508655202e03dc3da88330dba3d52116ca331436167c1c383d903a1085e18d8f1701960a4402e42058b3e2a0469785f91821076e2fa8c1083a3286c26189e51102227468e41c3873a0b2c74f840a837f32a40858a76837319b43a88cb904ea1faa0dbc69f0e7d06c600d8a9e835329a45ba8a8c834f23445ff419785f21f9a0c8c6e512f1055606e832c80371dec00d40e59432065a00dc7830035008e5508a9307f62a2200dc01b0046039208dcb2310e605542c040d18142335a03dc71f222d008e54d807b0046006c068860d0e6a13dc56085f1023604ec15240d181a241143dd903482ff072c3f7414d902220343f6814d01b6390a0b3c1fb069a0c620b1c033005e3af44c7414d90321f9c06d8530828b391c232407b8ef601ec652413f95ee2d9a09cc3cf1f6e01e47ed84d480f7006c2cf878100f608dc54d411f808e0642085c633112501e67db90628047006c0118079194d03ee39181a680f301e411b8637003603963c0807a813f1bec241817680f3006c0118a9a80cb10bc21a901b20720a4c0b483d280ab168c505402585ea2e9a011c781015d006e01290e30e46006c3bd8079013e18548038cff00461f440854023813e401c01290e30e46185467f8d932212019439980550046047c03483d10daa3b9461d402380aa006c01290e30e461dec03c809f200e185467f80fb1b26442403290cd0e660f8c11680230d2200ec2c8858d09b5015604f9007004a438c391861519fe364c88485f300aa1dec00d90cd0e66192408f806922062914517827707b2039208fd0e30ef6006c012807900ca027c39190070c2a33fc84580fb8abe13dc3b8409f80ca01543bd802521c61c8c56184eb2115019600d802521c643340328615027d019602a802521c61c8c665823700de006c866877b1e7a17ac135809f225a1d8c2cb80650272058c0a2806a813f) (ReplayFast.packedGroup 6 0x15c460842a38c260a8c81b42eb8ef6413a170c91105b7229476342d98d762cca16bc20f066a0bb406c857f18423d9216ac70511410b0e2e5804719a20d64343807100de3c8c3b28fe10397072c12642bd81963bf215bc51b063e28642c88620854b29dc10dc9e50436291a133c0a10192160c5344157998605c428d844b0d4e0172046c7d90b960d5c3bf8d4f0efa1e6c6db8a7714ae2a5c3568a01092219fc54640379376006c4e44001967a2c8c2b58ead0f3e160413f81570a1620343fa8053105a22c448b8267000202d4180803711c10006000808d18bd099e591856b0b02142c22f86ec8493000404585df1c7214b4272423994660bd411c42479f1e236a11cce71148e2aac53b89e5146625d4271422f935e2aaa110cca90036042210cc38106f6065474e41098432042452c421b8ffa28ca10cc109197d07de6a28d2c826304c486c419b85da066a0dbc20f091e1c7434741a9948e286c6038aaa83370e1c6ca8bd681472aa41768a8d155612ac4868875014604843be8333073a2a5c186830b0caa02840e981e314021dfc35d8a7713fe066c10382470b2e0b7c803412182be172c4868a4702422a943be8db7152e260c3bf849114ed0486555815f0b962a3448086df0242164c2288fbb04a1068e2fc843f199d04865558a8d0dbe0bb40af85cb121a21d448089c912ee17cc090877d152e195461a87c11f7601ec5f784510ab21664050830d074a1fac3fb875082bb172c32641218be62aac54686df121a240419a877d152e19545aa87c11f7601ec5f781dd060e0c0c22a89c9135a25dc3d28943128a1564490874b0ea21c7416687eb10d21f9c40c8121034605720cdce6d1501057e0af8aa882ff1b847a6415f895606a453488d102fe16042fa815e82ff29a42b5815f833e2a0209cc90d173a22043ae412d8da61b54132826304ba24d41738adb0cf2439423d84732036017448c80c10f121e3c341843682232a5c107833505da27244d6879f191a250444083e70221044e3a2805c82232a5c1078f64821b22dc5cc8ec68207078c36f8e50820321d418a8a6881ff0e641a08bdf187d03ce2bd85cb1ce62eca075c48b091e2ada03cc5fb025900ee6e68a648073324c53f85f514cd00de73d86ec8033330c818401180ba2d0c5bd400f94ca37340848582801b0d4c023801901d60044355821b043200dc02e800d05c61a943f7800f1b0e06cc08980bb007212742b2400f8ac20b54394851d0ed5003600886ab001e02ec006400f81d600dc02e801106a6011c3558219001e173403c803b093a248a03cc469124500ee0088353008e1aac10c800f0b9a248c007804700221aac2e48b2700f2057a01bc0110d56040a008c00f0b9a00ec0088353006e2eaa04ac4ef0da500de08683c102220f041a98239027210da008c03b078203ac00785c30b9217341a98047006e0b7416b805d054a02ec08680ff1db600443c387cf07e210c201bc03b06a62eac3f781ed06a6011c125803b0782003c0868037044100ee02383530076028415b800f0b9a00642e485c319ae068400686bd00462a845328a7d154e2a2453a86df1b9a18ac6e48cce802311a40088499057900ee1a98047056e003c2e68aa90076068400785c30b92173400d80f305c61af404a40f3954e2a845328a7d15121b7c0c98b6b199d025604a809c81d700641a980c5036a335a04ec353008e05fc12540958032011c1a9811305ae00dc18b87ee80730d4c02387530072017201dc00f0b8617242e681010b9a008a01cc353008e0b8c2b08fe109b211a401c400f80320d4c0238119012a108c05080c9017606840d9809d01d603cc007819b007606dc0e781f6836f00ec0798019084606cc02383530232032435581b7043600447d241f7845e3c8c26d825f0a2a1d4c02e403b8032011c1a98119017603ac21181b301e6003c0cd809d03420324050803b093a073c0fb822f8d7e04020fbc0190846011c1a9811901760254064809d01d603cc0d9800f033600ec24e844d039e004416b8487034202847918249049607dc6f182b100ba146436b81010ef634bc29c8a68833716e424d90b481e703ac00c9043033603cc0cd8019008e0d4c08c80c9039f02bc011419b812a011c35584a109ba157402e810383ee0b743f740f380e6006421181b306a6011c08186bf19a203cc21589c70585040e04e801908460684023835302320324050810194ca29f453a8dcd032618ac46740eb813a00640238353023203240758d270a8a14ec35b86bd0d561afc01184d708a22a4c5508a65154e2a246e6910481d7006421181b301d5003e0f6905b001d03ae07080e38f0635aa070c63f0036190204ec09d0032011c1a981190176032404a80ff1db6108c0d9849900220b5c1e080e116c610842078cfd1535038600c8423008e0d4c08c80bb0192025407f8edb0366126400882d7093612741e080eb0f9e1f543c3409d808e0d4c00c81190176032404a80ff1db60f0404e911300b9027623484db09ae1af42ae82d10a2e1ed204cc7b10a3e188204ac353018a06d468440198032038c35f91668033040400c80c90b3244b428d87588033038c35f80230202034c1a9804700323c9c0d08a6514fa29d46e6862b181e3b02011c01b1551006607186bf0d6e027435e802302020d4c023807100de03840cc81b30336)) (q (ReplayFast.packedGroup 6 0x11c2e6821f151a0bd432a90df174e11446d841458af610043be80af15021dfc53b8a1b0bea051466887d305da0ccc1f180d30b56236c4718b9d110e23cc54f83290c9e10140c443e38b9a011c35f90b1196200547d880710952097a0a2ca810bea15ec1f841078efe067c30f81070f960f8c01485f31a5e04247ef819f0c3e041c3e58029028a286a0cac38106f606541fe43e789be3c8a0a2c19f0c3e041c3e58a69033e041c30f87cb1502067c2f981070c3e1f4c3e581091a5e051446d88f114ee16ac32780d3034232c46c24145833e187c08387cb14ee067c1f181070c3e1f2c5238365033e17cc083861f0f9604246978144831327244d683331646160c43982ed023630fc54681d30d6a05da0a2c33316460dac2b78c03169e22a417688e11c721764220850307ca23cc4408b9d1d3206242d4812b028a123446343e59042192c0958525118d041e66a83e307ca0f9c3bf86bb07e617cc0cf861f00521024084810714163ecc4ec4107833e187c0148107033e187c2f98ae7050e043c2e889df0dea1c8c3d887670ac2405a204ca39140a2b9c4e943f399aa067c2f9861f07ca0f9c3bf86bb19a21df43bd8a5714ee2a5c60d840915190f9e1f383e5033e187c2f9877d07e61dfc0848cd10efe103c3bd8a56880f2c8c1fd840717fd103e207841708be41c44668b23173223c420c8bcd14f63a0c5484419985229ca20bca6d150e308c541440f8d6a1dec204c115153d0fce3bf83e707ca0f8c0cf861f005217cc08483f3139e1dec14344078dba31a408d43ff90fe236c74b8de687f723fc59184e687e70fcc5058fb31471051645488e11c721104095883f115e05143f643f395c2304450243f1950215ac7ef43ef87ea0fcc1a043e78efa067c1f283e3146e0f9c53185f314be1dfc5248a5b14b204247418c2f17990f9e2f98cd10efe275c52c810918210f963bd819f1b010f8e0cf861f0faa2efc28f83b1207a0fb46c083e301de067c2f9861f00521f545df851f076240f41f68a1b0efe0a1a1f1c19f0c3e1f545df851f076240f41f689e519b2067c2f9861f0faa1df45df851f076240f41f68a9719a21dfc6978a7714ae306c51543d5940e33ec50543d38c2a02ba1e8c37d17fa059402e40c1818201a21e7c5930b2e11d46ec901b06f90efe79e8aef00d10e565ce88d10212064c4d8439184ca0e021b0c5f9056737c4667406b9fda0acc1f5834080d301a4035406d868e314481c913480d701b403583408523032c2cd41cb8d76172c02581cb04950a1e1108a770a921202140c28105cd09a62b58fc683e3401c89641db914624ea0e6c6b70e7d062601780311ec9052635b8b70822b1bec072c7af0cee146c1ea40cf94762dfc4f940758ef6033c34080750196039402d8b21019a045418c8721052201243d887891e45045634080750196039402d80cd1e161e4479140cf8d0201d406580e50186033c1df81f1063212e43c687b081cb32dc02e82690f69033e340807501962c8423584990b2632dc06783190e420a4402487b10f12136a067c46b1e16136c3cb8cfd153d01d6590802906360c7c70885970b323c2c65b861d08d6375c0f88797077e111c038814917d100a61db83cf0faa1f2c3e98075002600540e686810052039406780c30efe0c6c7698f0b0f2e1e6402d85990e5611fc09e844700e60ff2067c3cf072a06243e58361019d00a60e68681031201d400a8013079e1f4c3e587d506c20edc47581db00921dfc14382b506fa04546e586fb0f121e2c1fe867700e2111c0144287879e0edc03a809b07a104561db8381022a015c14341cd8efe0732158cb810b050a1e02d82870c422df20e6c1cd1a75076e03a83cf076e030c61d831b03fa1e6465b8596839b0f3c3e581891a5e01d41b083b7072a2a044f28571039a076c53441cd81860c6c3cc85970be630420c4c075002a004c1e787cb0faa067c1e98aef1e663c340c48d7a81cb01d400983b716a2026c2518ed280eb0f3c3e5836100ea0e540cf80cf8efe29dc697810914d22a040ed89e480eb033c5be83cf076e01d45a1870f0196085c75787990cea167203ac0e5019e2df41f18075079e2df43e981cd0e2e09a628e8592839b0e445624075879e1f4c3ea807506c20edc3cc87950b8e0c6410b804b039a3dd438082690562092a1f1c3cf019e2df43e587d5076e3c6c1c081950f1a0c6c10b8ef70a2614742f48f0712fe0ff2106c5930b2e147439c40e5819e2df41e783b700b61e3410b40cf879e0d841db87a707a63b740678cb705060832067c0e5039a0a0c067816f07a31e3418d40cf819e017418d8ed30a361e5c33b43cf876e1ecc1e883cf07a7184c0cf43d1876e1ec43d9851f06be004c1e88cfd00ba33e404d8dd687a3015c76b43cf876e1ec43d9851f06be3b741438cb700ba03940b781cd1da50d861db8351161a0c6418d819f018a02ec1b0828300ba0f3c3d8851f0f650f3e1db835106360314586819f01760d8418c81cd05061f543e583cf00de09a456283bf00ba01c43e984ef18e61b4a1e7c147056a0ff41be43bf80da01ac03482ea86c30edc1b043b3808e3d9a1cac7cb0faa291a1c8c0cb0b2d0d8680e8f1a86bf0edc3d887b3162a2d0c3888165143207d408a435384da16021a0c2eb21150c5637d8dea860f17d42b58b2a86070bbc5a343018c56) (q (ReplayFast.packedGroup 6 0x8b653b8571150108a608386a10d72058c176877b14ae29dc7468a9682c703944fc40558efe0152067c88315ee1fec43f88ff0caa27ac1078be703c60cd40678228827f220c57b87fb10fe23fc32a820f17ce078c84080cf895e2c6a02ac3d1020e1ae435086bb01ca015408c8fcf019e293c5258a4d14a242742b886551cc5033e02a811907a2041c35086bb01ca033c5138a6d14f22a0c11982db1109033e02a8119020e1a8435d80cf1446282c51c89f1171229ba067c05502323f3c08386a107a21aec07287d3019e28445148a7b147e173c7bf8571070e21c444488a3104a0db4651824f1e961bd436c85f320a5033e07281070d760f4402a8119019e124432a8be713e6279c2b88402819f242c439813f0ae228340678a24827f24444528bcc80ab041c35083d10d721aec072810900aa296452e8a4913de297c4d8820f092204fc46f40558fa6015478085f3020e1ae41b283d1021209ac07786a10d7603943a1879d02c6262c4ae8a4f140e292c4f689b7146a29441768335041e0614230822d10ee21e457687fb165e30d4162836b0ddd08b623081e30a56362418784070156215c11641638fa6015478085f3020e1ae435086bb01ca058c4b28995137a283c20a89f514da28f45419165066a124446d88df11c60dcc5918873117a2bdc44380b31aa214ac26883dc82c71f4c02a8f010be6041c35c836507a2042435086bb0f3a117c83888cd11a6235c5cc8aed117a21ec0b189bf046e2f341ea818513e108de0838b9108be0f4435086bb0fa6284451f89f705da32e429580fd0dba08dc27f83ac80ab0f4408481070d421ae435d80e51f9e0ed41f180551446287c7468a2880ab042414582af02120f8c7e783eb0caa3a3402a8a3887d7117c7e78a11147e27dc2e78f7f01fa0e1c4388c251eee222465186dd06da1c8c6d943e3944e29b45278a83046630845e643b581ca041c35d86a107a204241d4ca1b151a28cc5238a0106062a5a157ca4f140e287c4f68a3506062942145ca5d144227bc52f8a09060628da135c1070d761ae43bd826a82331f4c08c8bc28483236c630423b94660bbc50d4209848229a2083c1070dea3d62083c77f0efa1dec3e987af0f6217cc072828b00b6082430b861b0a2e0424083823b00520abc5198009151a29a454b82f516f1041e3e9877f0ef634bc3be83850be6039408382e3151a29a454b83a90caa353c267410782e20abc08383ca85171f4c3d787b102e201740ea828b0fa61dec52083d10c42171c1da879a87a31df43e99075015d039638286ad0fa603920c3c6af030d0ade28f8cc307a1027e37d8bd9013e0ada04cc0990f6508f63ea83c1116a08f467e42998c56308a139c0c504e50046359832900220f2414c438f87822dbc3ad838f06350eb63d78d5f0f610d9e1658260856f0adc3da4345817e01a2194c71109a50a661a8903e850f1bcc6a3423d869608f212bc257033e405c27d8dcb0a86041c44b42578db2322449a9017020e372a0e3c94511ee279452b8aa50ab20cdc4f288bb110221d4519839305de0bfc4e489ad12ee2c441868e3f0142166c22884bd096603d4244848d0ca2168442184c3038e420a122caab150208bc6678c411d0504462ac8110845b20446d28d5c80231acc00841f383e60ec4598870f0faa3e4457e851b0cfa322454f41f38faa35e20dcc2871435057e38e85270e95028e051815e83130bd47318d2c82a71b542a186d8825b2d545b28e78824316a42d6862b12d9047606381710b2d046680b87d30c363c02089c5cb06a2032408c400794d2172c6a98aa50efa1dfc1468a7714d2172c52b8a9709221e742008559139225dc090891f023a17cc3058609000e2a7c2c98f250b2e114450d80bd018e12cc45c88b711fe2c3c0898a8d0dbe01ec0dc41138b2636e423d8c7d02262462090c5cb152e12442ac874311762e742598ec508a22a0454f8aaf02ba164c50d900702421bfc6c1873d03e62462003c5f3135e164c337800715190476534835701de295c54b894111e610042ac8743135a2a7c08e877f14ee3a0c6148653150218a43198631034204b454686b5020a286c62b8a3321ae0eb412286ff08ad04b632a86df0f4a2b1c0a989c0823b29a43bf804d14ae2a7c3ce85cb06ae250447985590e8629dc7418c290ca62a0431481a1023a311c0638a1b17e2315c87d8f2718fa04b403783eb053105667548a46828b291c16581ad150234bc32788f111f622a43ff8e39126e0d9c1a240ff815e095c038c5f51501001e54b86550922114425988b9116e23fc5cc80071d8a2a02004c6bf0312286c0a28a690efe171c08787d30faa05643be8009008e1a1c03883e7088e164a004c14514d2171c35f877d0312286c08787d5148e1f4c552877f14ee279407f8009045905660c483b481ff06b453b80d906660bb44d68977150234bc2b88c611822236c4718b9d0bf621cc44387ff11e6390c74c80ff02b1051611a857b033e15ec3bf82210312286c5408d2f0bea051452387d519a20a1a0c4c6bf069e00a43bf8a3314ee06243be8cd10f362a5c4f285c7044202bc1188d2f151a195407341898efe1f4c0c48a690efa171c54b80750f562d740ea41898efe15ec0c482a5833e34ba0c4c77f14ee15a42bd87d5005228cc3be80af150217d4152857b0efe2a5c53b85690d7e) (ReplayFast.packedGroup 6 0xe40848aab0f3e29a469789411b922344078841c82271dfc076857b0d6a1bec37981130b960d643bd879b0fbe001c55541138df6008c3bd8aab1a5e1b745408ccf12822e7453b822d193504462fc830081fb1ad414440ed8df6008c3bd806b0dba03b40888aab051a2a5c50d8a81140229a42ff82ed066a1e7c7068ae881db0384200877b0df6008c03586f30dba03b40bd80fd155503b61eb80e10ef601ac3598bf118fa1bf480d8cc706fa359c09b80ec82231dec0358bf10de60384200877b00d6008c37d86dd15560d9407ecaa51436280452b822f0221038637d877b00d61bcc36e80e1154a286c5558a471576250c490813e81c31bcc3bd86fb00d6008c36e828d154a038455589ad12ee272454b8a1b15022804523820914d217fc17682e907c23adc1ef8fc701561c7469a40e18de61bec035877b051a2a940118aab14362a045008a4714d217fc07e81c280d71dec03586fd01c204bc37d8f1502261dfc55580230dfe31f436e813106fa0dec0b28739026e1b3c15e803500d200e408486750f3e29dc2278941090e2e74090413181c201ac37e812f1e2a044c3bf86f301ae01240118c7d083e0b440c682630d9e0de41fe8199031e04c4034819d006a3c5c06587930f22042479188e6833b1bec0118d2f18fa19d4338844f090e129c144861f007205cc53b8a6901420dca0c6c06b083e1bf4070812f1e2a1dfc37980d70092008c37f8c7d070208640b287390db60af401a831b102e0424338879304be239a089c26503ea331c8618194817f04246978c9b14ed01ae07086fd025e3c5437d80230dfe31f436e829306962ef47ca831b0cea028405f873900d20e041be80390d9e01ac3bf844f1a5e12641ca89410f3e2aaa070c6fb18fa1bcc06b80e1198605bc18d834b1cb9038601186ff18fa1bf437d86f30dba038478886750522035c3bf81091cba11f4697803915561e7c4a0838b14ed038606b834b0df61bcc72e402398fa03840118113015e0f4c2f180cb0cea3ac42cb415d8c0a2f42070c0e10227006c3be8aa881c3006c63e80e10226006c06385cb1551038607081ce822702bc55440e180361bec37980e10dfe1b748038aa90efe37bc00d8a33155629dc50d8f81038e2502070c023033e044c63e813b0dfe401c2f78d1f0d9e0e0c1c09091033a2d2c2d980e0822731f409d8113072205c42f5411398fa04ec59a86ff0df60efc0898069198605bc0de4113877e13dc2f8816502860174274806881db11b403440c7818e18542cb404d81920d44026827701da1dfc3f8847b161a230418e40ed82260d442e58c47031a05742df80ec858b0bb432a83351ad90abe1ab81f101920ef418d429d841e0cd46bf428f90da0a72119c33904650a2e6b0831284d709641dc8ad7196e1eba12cc7b30c3a33f2127c3c9063508de17681e31b3908ce1ce82ed189d08ae46688d1114625042ec85dd1d5a1404095839f15bd08a632a8c2683ef401c2c9859720f211d439c41858192388a042c6bb06aa36dc3ec82e30b8e072c039808482db0d3c2e580c91e4a433c115831c82c707ac126413f948e28044e28a56823305b414783170795041e46e865082072a945558a57191e2a32072c33f157a0e740818940809f2794523804f16d62f42038ca69150201c44f240a583b61772040c7350e6e0d02038c2ed060d019e0388a6880ab124445f8bcc807f04fc03381070d76039435c804d007e1dfc3f886a1023201543bd83a880cf019c04083d1020e1ae435d80e514ba292452d89ef0caa0294662413f80ce02041e881070d721aec072877f167e29745248a5b13de296432a80a589220b845f34067820e1a843ab403f80ce041c35087d3007e02048198a5e80cf00fc3e99033007e00a404081070d721aec0728a5d149227bc4eb8a210caa0bd42a78cc4807f020402a81070d721a8435d80a5027e046452489ef14be275c5048f5d04b219541a1803f05da019a09fc1070d421d5c7e780a50102015408386b90d7619540b18a4913de275c5048f5d04b20d0c09f4163820e1ae43bf80a50caa3f3c02a86bb02c627b44f88e651399058e08386b90efe029432a8fcf00aa083c0b18a4b140e275406c83351cc60caa0b1c77f014a19547e78163139e153c5054163820e1a8435c877f014a19547e780550d76078c19a816313a20c0c59f85ec82c7083c09fc03f00cd029608386b90d421aec0728a0f13ea293c54189dd0efe0b5c5364081827e1dec08386a1014a01541e886b90fa6058c0c2877f06ae34bc0408bbf0f5e3f3c2f9822914222c94503418581ca041c35c8055027e1dec35d8410827f041c05287d304650206385875b1662020421b40a58ef60292067c3d90311029608386b914ae033c09f802900aa0f4408386a10efe34bc53b8a97014a28ca09fc0e51519033e08386a1152e041c35d80e50f3a04fc51e8987136a27ac502845f041e0cd406781f7030904fe0728a8d1436041c35d845f01ca1e74500813f195e24b2119c34b07820e3c3d8405580aa0f443bf810880ab04641e881070d721aec02686a101ca1f4c59f82330b961dfc11b87f10ae2015453c89f3141a29ec2d083350cfd08ce3e981070d721a8407286bb02322cfc1e882330efe08de51c8a6d149627c45378a23195e04fc8198a0a84671ddc3b98571149a27cc4ed854f14f5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0248a1b011a171c0678aa50efa2a5c5008a8d03c61b7c5aa8aed12863e0420d40cf8d721f64087408d9402012450d83351402001c546804914361df40468aab007e2a94057820914d22a5c32a81e3184e0bb4107857d046e2154113890b0e8e30aa046c0af00ce2a045348a9703c627244bb89ad0106291c0588aa5011a353c198807081630384808408d935a25dc4e48a9714d202bc0338083148e0824540865503c6353c74989e50b820d0c7cc80b10172325c53b8d2f05e60dcc46688d311ae23442308459190a12545878b9915da1fec41c817d125d020e0f1833f073a2f2462688d912821bac17982f110ea0a2c77d4075831e2a02024c77d0efe02345238a0106722a5c1078a8d0caa001c0248075045a020c01480cf14a5020e1168d2f15020d442e68a4706722a3432a8aab135e097c529808314d20bf403eca6914ee25dc46d88f1037e36446d38ecf0c9e034c06d807d0342099c08b408381922c342cc84751e2901d61a880af03e203245ca8b0c809329dc0468a4714020ce454b820f151a001c4e48977135a01244f281ad01b203dc05785c700ea2aac11c812d154a020c2a685610abe3c540ac83d7065a221441b88f706e21be43294159a1420dec1be81f704aa05041a040838d7202bc2e3835b1e46137423a8073083e09642a38f1505ca06540419006825b036419c820f05961b7c0ac812d0262246c44c81e10e3e05ea03ac0070b8e023454b803f005201d41c289a681ef279453b8a471a5e08b4102821b00522aaa046c77f011903863688940811b2a5c500820f000e2a3454b8655011a353c54f823d15562a940708b0f0d1a3d3c38f86551556353c55286df04a22e6453b89c912ee064c19180f684a329dc358882514d20abc116419394ee27244bb8ac90b4a2e6432a81590216036c16082f71049038636f8a9711fa24ec7dd8ccf08a22a0470280ae811b29dc1a58a8d152e19545008007139225dc4f2833d01b2083c04685c71d262a9454f823d1556038436f815911fa2d547dd81d308a20c642c98611207105665878ac9173201ec0c940e194ee2a0469786472021023653b80d906962a5c5348221015e019c4e58d2f1efa2c8c47080e715ea0eac529400794ae280400389e50efe1df414f404d89220942003ca5714020b442e5804d14360cd4003803f15562fc4070865f014625040468a47073a2a7c3d086dd046617cc11783770b2e164c05e910708fd038654f82d1000e2a34356819b148e013450d8a010efe00fc5558a7714ae1df43798287152e074c49a820f09220b6c7c9400785a2013450d8a01066a172c3bf8a5714ee27244bb8aa5153e15640038a4705961df454b820f09220b1454680e102b219f401384511a5e1ea425941599402291c16581d3126a089c36a88590e36247c0ac410d958a3b8a003c2d10af601345528a9f20522aac5f88365021a1df43c480070835043654f82d1009a286c50083350efe40a45f883651556295c552855905da172c53b810f0efa2a5c20d80ed041e124417084510cde12cc0868a8085c3166433e80a103a624d418782db8daa243c43b42d18efe03bc16882d794ae2a943be80fe85a31dfc0f9c10314ad030e52b80c302071df416840c3844229a453b8a57154a15640618aab176e040c07f869b064a23c41528c2881ff03fc53440c383e6030c5468d63150103fe07f8a9685a300fc555874314d229dc4e48977135a2a5c0578a811d8e000446d42c5841e0cd40f182c510c90a66738829885870e4c05442bd970e2a9215acc5714350a7e54b8a77053e1dcc3bb854e853f29dc06c8491041e2f844e588e30eea221c14f40d78daa1b642a184fa8113353c3bd8a47139225dc4d682b514361df43bf80d7152e0a3453b8a01030e29a40578339025e34bc5298e7101123eba15ac77b007e0ccc1ce8a9f0c0e0a1c23c81d3176e23620e1c1c30be637ba0e1c39d0666070a123c2471bf1041e53b822d1a5e041a14fc21d14ed0a661c3889085270a4c15a85eb0bde15041a0429382822bca148c74b0ea209d414f87ea838342940e084f10dee18442f78377017d0a2665b83c7196e07f418f8cb703fa18745a185910cf909de38f881e84bf083c06740018bfe00020c2c34d030909662a2853f0bd109262b885f9131216a2115c06d21ea1d6209fcb23027d08465298a2e839f0e7475641c7890e3b120e1c8d903a62d7a0decc45120d06be2fa8298833b1dfc2e8419b8b96354a0ccc5f90c56303c763401984b2006477f419381ee0caa0c7c62b0bfe211c808418d8a6a0a7c40c417b992a395481640618ad617742ec824902560184272417984a60722000cb2300023aaa0afc2f301560c3a02ac65500a901f603e822a828f41dc10841439a9e0b0a09fc57b032504e619d8138827b1dd45d041378caa057a098c65516c10486199819a81873fa40d84069818601a2084c13700d103c609e8068817b02f403440bb817601a205fc14300d1026e04d8068810f021c0344015802a051a009c013028d01de2fa858880d71b7437986fb18fa052c011806b01da044c3bf80f10ef600e469787df154a2aac3cf8941128a2e7447b80bf185201da078c0390cbe10043bd8aab0f3e29dc5348d2f128a23dc4a08b9d11a200e40848c030b5216ac0788dc901f209b4656817908ca06bc42488b081e3) (ReplayFast.packedGroup 6 0x7044bf8b5880c7001c53480630b8217340048221176e028c0278a1b0efa02bc07b40a3800e018c0048aab0b9a27942e0822114d2028c54680c314360574466877d044208a454b40c3800e0d540048bb713ca088453b8a690efa2a5c0578655150234bc63080e711b628cc59188e107562bd203aca7714d202bc03a40a3800e018c0048aab018608c450d4063833a295c07785c502060b5a024ca9713ca25dc4e4857b0b7a171c0798bb314ae033c477889910e220c445b80630092291c0d68f9317ae2aac519803f153e0af431482a31a5d018e24889e5066e0bfc003822312ee26b44e481d30146291c0d6837117c62f7c6e2830903a2104c1ef83e100c62ad4437880f059e155414b8c80814712444f2833705da0bfc00380a3154a2a7c06b8559205212cc5558451061a0e141c98a3300e200ac2cd8dd9052501c6540822f1d050126038857b0b8e2ecc0248a5680e3279419b80af00e101262cf8a9713ca0cdc003835505da25dc4e484ab092217440678871116e0c3c185838501ae1f641718085009210ba06bc0a1154a156425984bb08a203d4083802b0b35033e24880d9066e2b245cc8f6517c2390488c8f69111d030e067879d0d6a29a45db82ed0efe29dc2e880ef0186291c1ce8bc90666250446c88d112b1033e3ce85c70b82173407040498576072a011c02300922aa2056c9a512e22ada024c01b167a0e4c3d18d2900471dec0118b3d07260122011c77d0046006c546802b10e62cf41c982ef06ca02bc05685970b2602841868f811fb21b7c1128333154a033c52340ad80462a344398b3d015a1b2c55240ad8b9627942bd8bb3000e0cdc588864303a6028c523402381ae006c0568cef000e1ad4439879d176e172c4f283371622074c54f80230cf1035e1c9877b167a01263ce804880df10cc1738d8f00e601bc15540ad90e62cf41c9879d05de1dec00386b51f021e8c36e85f30cf2074c18880a10b2e2eda051cdb70d760d5417185cb0b8e0cba046c77b139100de3318e348057006c0138a8d0be6001c0468aa5033e184c8038aab0dbe00ac0b685cb06b21df450d8a970caa00dc48088bb121a3eec5aa845103a61664050870d148e0b743bf8a77014627fc52b82070ab2124483240378036009c546808d154a001c0cf802b0efa05b450d85cb0c262aac36f900704de17cc2eb803711e6247c4a08d69148e0b747188a47152e2a9400382230be626b42cf80a314ae156409740a38d7e011c04e807307cd00ae00d808d154a009c546819f0c262aac36f900704de184400381b1044617cc4bb89ad0bae00dc4f2877d152e1954051840106aa0b743bf8a7701b202b452b86bf0456286c176833701ae23cc48f89410f4a00ac080838504ba4344097838107ae155c2f284c3101e257c441886b0e360a6c166874c825f192c3a587510c661c7c0c68d4a81af24044408ccd16a902b62ac85850e3e1c7425a8633103221a416687f717e5028e5468aa513ca2aac5238e31035a0cec36f826f000e088c4d680d90c8628cc30c8a1b1ad21c346d186231282250c05685530aae0f8448088811242079a046c19f0efa1854046801b200e035c01ec01b007e001c2e38db7148e0b7c55586bb0efe29dc0a189e501b20cec32181ad1466186450d862307ae39bc6ec859908d602fc0f5896f049a081c01e8be51ec9023600d8027151a2a5c32a8007200e0b7c308803f15561aec2f98a570efe29dc06b812d143604bc2e5819b0146291c4a0833300562a7c238825d0e3608645c7808d1216028443981a8825f29dc4f2804b066e036412582071ef627fa096c6bb02da012c3a940d7846a001a013c0270036035a013c01b025a009c0fc9007033e2aa2096c0071551045e2a9862d0c9504061d2860b0f4903b678c81fe81af008c54f40778c5e01da046c5970b32055c23f40898fea204442087ed087a3a3a024c22f04f100ae15a8a328053005c06b401182ee1bec644867719d211dc23680731dca035a003ca01000e01243598089154a2a7c1468a69011a19e401581150faa03b400880291dde279452980670efe0512076ca0101122a9400380490d662a7c01581150faa291c165808d0cf2074c33b846d08ee0a3450d8257066a294c11d82988057012400386b3153e023433c867708da11dc146802b126a067c06b402b800e012404486b3011a19dc23b8679051a07f40cf802b0efa04bc23e8e5c8057001c024828d14d21acc046867708da11dc33c81fd00ba07d41a28aab176e1144104858111a225043d183850056043a046c049153e1df40764089800e01241468049011a286c3be80af04122a0401f8aab176e29a40038101148e1acc08b85cd06a21dfc0448a771a5e0bd4192807c822f001c024808d143604043be80af021f1dfc07b41018efa00fc6a7877f051a279453b8a69015e061c06c8a8120723b0401588db014204fa046c03f000e023452380cf1a9e1dfc2e380e193ca29dc5348bb7054a2b9a046c03f15560124003839d011a2edc5e48941020227941768088811b00fc55582ed03850126003804914361df404685c701c2291c087803f0d722aac1ce8a8d152e195450081e31f2619ac43b84510ff62bdc14e8983007a121c26d410f81c2291c003808d0b8e2a343be8a971402012450d8aa505960b12070c08d153e03848148aaa81c3)) (q (ReplayFast.packedGroup 6 0xcc4037814d0caa0f5c079418782de093a036ce4908f601b20bfc8a911b505b60b684e482fb032465b87ab069a41a2034c0690b2d05ee3d38c1d158905de3da8295196d05b6462808e82c7322433e415d96321ec430d8b3082b31c7c2d34157806220920a6ca75155218ac00d8a7c828f0dd44fe414583ea2e3201ec7cf07da00f2003c77b000d0136029804c82872cf44548f4082832ba4035413f87361032056c09700e1018e0428070805b00b4031404b809602b209ec04b1bfd0226016804b01110006016804b0001020e025802d010504ee016804b04ed04e6025817e826700b402583fa825f012c1ff412d809600b46de40eb805a012c0754125805a012c6ae4121809604e208ec02d0096053208dc04b005a046a089c02d0d81043e0258146821b00b4256410780961bc2081c02d009610ea080c04b005a090a07fc04b005a452a07ec04b074d03de025802d20fd03d6016804b024903ce025802d1f5d03c60168d6e81c300b40258e9481af00b40258aca819f012c016892e818f00b409e40c3809600b472940c180960b0205fc02d1a4102f601687f2800b00b400240af805a1fa2051c02d0fd9025e01687e6811f00b40258ab4811b00b4025881c810b012c016881880ff012c40a40538096014a03ec04b102101d6025880e80e3012c406406b805a1f92033c901163500ce1db8e6b013100c617a8a2e805f0aa4140402d934a00b43be8998805b00b44c7877f134900b603389930ae21a04018802f0066269401689a90c5616c446d88df11522bdc5b3868f132a1c6c4ce806b0da617e4829402d934a01c4016899c80e31f2c4d6402d80ce264c2b8802d006200bc0198115132a19544e5402d805a265432a84a50ae2264c033c01b135900b64d2803100661ab435989a1005a22dc5878b990d1a1dcc67a406385ee025a02ec3f506f60df4099804f158a2b8c369404f84ca0974078813309de017201fc6f50fae1ec401f8aa916621f5c37a87230021013646484e4809702344e140498512166c23d81d5063d00f61d88f9b056e1ec2015c6b71fcd009e084805c80232bf4369400b82ee002c19486fb0cee3224008850f21ca32dc85c400b80fe3bba004caa9000f1df4025803d153e2a940248007152e1dfc53b8009151a1ad408980fd0cf219dc52b81ef03f21144239847b00ba31e406088bd0b2e23d40138cb700e100263bf8a97009600f454f8049000e088c32f8655009a00248148a57001600ac68282250bd217bc7ec898102762c1408680be801729dc2488aa50ab2291c4d689c9150208b469780af1d8e31fc0d281ad11be1c7c38e800a809b00f45528a970caa1dfc53b804b0af625dc4d68aab0dbe0134540822f045a091469780b105663f1c798843d1c9a07140cb88aa809b00f45528aab0dbe2a5c32a877f14ee012c02480070056164c2cb84510cce23f44828aed159220dc58b894318f2295c2358475009e031c668804d00ba0b743ef404f800e012c024859308ea165c0508a7713ca0dc4523806d1436130c7c083d7079e28ca026c6bf06b2031c02380bd02c60172025c77f0efa2a5c003804d06b201240cf8067150229a401e8a9f154a26b44e48a771a5e012c3cd80ff14ae011c0048aab0fbe003450d804f151a195480880b11e62250412181a6809f01ac192867711b611dc762853d19a501363be89e50efe001c0cf8d2f00ce00f454f8aa501fe295c0048aab00ea2a34035808f0371012e01e8aa5000e1ad435f86a9151a295c7d68a96807b0124003803f1b6e00f4534819f176e0824025804f021e286a025c03d0092001c0cf8209150200fc5db823514d236dc5238aab0e8625dc4d689c901de013450d877f1a5e012c000885b00f9013601e8049000e00fc5db8db7148e2aac5e4877f0097251447b894111a203bc0248007007a067c5408a69007e2aac53b8c831b4e11442a683b303e500f654f8007009236dc523803f155600f402589e5040a38c2025c03d009600fc5408007009236dc5238aab0d761df43bf835914ee34bc2cb85990286146c52b8625009a0474124831b1435012e01f822f000e01246db8a471556028402580c900c5012e01f822f000e01246db8a471556012c031c2e91435012e00380491b6e043a01ec007009236dc523802b0b2e02840258a331fb213c427c806313ca06b40908a1b019601743be834f007a04b2031cdb7007e05b406380bd079a33fc02e82df2215012e024802b0b2e012c4f280c719fe0ddc5c283c3017a0bac13281411fca0e0a025c02b0092165c05080071b6e291c01f8aab06761dfc53b8371106621cc6038a1b019618640e090d70f8e4222024c77d00c6171c2e5804b000e028c1aa804905c60b6404282b903950126051840100c615ec5d985c714ae2a5c2e5804b13ca001c111897713922a9454f855920522aac0248a1b043e2a3436f82450056030c3149119096a236c46f86090c1623fc490829116a9030e2f484f100d9028e03185cb0146012450d40af950234bc7638c2f0579028e03180a3153e1e2c00c40a380c6172c4f28a47035a2a5c2e38a570af62ecc003897713922aac0cc8a810056028c5528a9f0c8604e451988f30c3240dc31482bc81472aac00386bb00c6171c2e5804b069e1d4c2bd8bb314ae279452381ad152e0664540802b0b7a06c43218a33206e) (q (ReplayFast.packedGroup 6 0x1c3f04061800e2a8202ac007154d01360038a548077001c2ea4039800e29d2013c007142d006e00389e28023001c364400f800e2a22000c0070e86006c0d487230076004409180930f021e0c02a80390442003c4b88aa715122a4c53a814d14ca000460d818f030211440138c028003001c110801b007206a43a18971154e2a245498a75029a29940c0818f1836295435e802720e2116400088f311e22e7459e88a90c6a338402682088003001c4b8864b181a15344f18001008e236c0e384d8804f233459188d1173223c44a086350c9633840f3400f800e088400d8039035225c45538a89152629d40a6802714ca27f40c08655031e306c041818d00e201f417d883b178a20ac1088f73010e003c4668b23161e2e644788b130279003e0038a65029a003c83880b508b230346f9806080ab1e0c049801102461c8c02a8027800e1b4c27a84e1002e006c553820902c234a4453802707de25146294055800e0044091803b003601540338aa7151227f450b8d290465019e003822300aa006c0d4803b0022048c3c084010e862a9c54482d31a521e8c4a387ff0225015600d81a90076004409187810f0605c404987230e8601540038aa714ea34a4033830113c5019e003816f03a229541c288011d8d0156003801b035205c42bd8aa7151229d40a689fd1a52001c2b8865512e2015404380911ee6236c08e8a2e80ab15c40c0818d031e01c441d805509263b1446d8b9d167a22a4479885b0bba2084095405580fa22bc2b880e10146082c02a846300ce2c6c7978634831f0e840cb41818dd2411c1b088f10301019e070807d03ce22bc325846300ce23ca0c6cce10ff22dda048cd310ae202446dd884b114e17720b8c0071525044e003840105a61e8c4a08875142e2a4c32a897117da0bb461f884303ba079408980f103560a3a0b0c00700362a9c5178d290412076c42d40938f02024c36e80110076006c0d48783000e2a9c5448a931a5229d40188655029715c47e34093800e00ec544814b012619543c08a928297006c0d485711949044e00385770af215ac3bb897108020b4c50b8bed04663e4c08981dd03ca06b4078828e81271e0c0038011154e00ec36e8123003634a47e381a9199e24ec451814d0bba024c104894511ee25044808a8906ca33fc0a5800714ea05340c786668247001c01d8011003606a45228aa715121e0c3c08a75152615c432a81610dba33fc0b881230406285c11b89fc82e3001c69480311f8d05860b08007007600445448a450f022a4c32a801b03521e0c53a8571029a1c8c5538d290246285c36982ed09c2212c45385d882c3001c01d801115121e045498655003606a43c18a750ae21c8c018884b114e376c10440118e461f3437a8bfb02c2004459841618f9a3d2c0b081c30e4605c431c41618dea1f3439187b10022075209ec1e70c95048e391847107da349401d8b390246009c0b08cfe823b22a42ee8b3d033a2c741b488e081f7195c32c811c81cf001c53a8a2f01ce278a01dc00712e21c8c37986d309c2197c00d8743042e1abc102803b14ca1e0c0c6820701f62a9c10487d111d2229c52288d1128a04f4838418d8e461bcc36982170d5e006c2868537031a13ea10bc7230de61b4c47682070f06001c52a84e1003606a453a814d0ae21e045498bcd02fe0822103c2070de61c8c3e6803f20e50826003801b035229d42b8814d154e34a42ec42078de60fe2102c6f318dd009e36a80270da5080e3e883ed075e0b8c101837c83ff001c54d41f98b923f9a0fbc2f5087105b60a885f50caa07c4470884b0a66037448588a708c201ec0b685d883eb12442b88ba683e7006c0d4418f887a063a0f8c5710ba616aa0f7cf15042d040e177812710860dba022c1030666104c022839900c507ae0e98bd88093166c024847b0cea42e20f3c0750ab5078e2e48e0680671f3401941d18192433a0e5c26d08c507163da837b04ba32da0e1c7230f9a1bd45fd901707762bf44cf41c18f9e1bec58a8b3115fa11dc0b141bf8f9e417a0dcc5571c1d048e1d5831f06360d1c10040298df600a40fa90b908f62f62027c5510e3a1d2a013c26304ba013c1a084ed0246009a034cb4500d105be00685c902de44b2060c0db018106c61f0808e823f0d3435b811e8353001c53e41a78f021a747f385c71551067e024858f0cf906763b9814283372cec6e14099996e0a1430e8a9b0e463fd2019d02300360d7c1db8bfb01321eb40198a19069a3dd209ec79f0f463d2413f850b0279066610a83df064d065e0d58c42832b02842c341939bf215bc222814e82170cd4085415f9282321448a915482170bb40a886551d16078c47088230ef22094299849510ae236c4858aed10f62334230810b02be0dac067418f8a060f920a7cdf9169e110c6d3408b8116053c09541658672244448988a510ba1ffc4988bdb02c906362258676815b02ac05980ac830b0e348148aa88053186c65b861304b600a20b7c047069a09cc0c2416b800a22c205fc39b017d0596403808c81ff189c5e6406f95361f3c3d985f30f621b746a08b1519fa2a240a5816500de285c3c080ff07da0df207fca930caa006c53e8a650ad6055c47e88cd0ade03fa037c7cf0f6633f40b78165167200c40b58b151512350453287b10e06147c4b8878106361e0c65287591526) (ReplayFast.packedGroup 6 0x3eea01dc2230021005e2b585fc800f005c0038083004e00240e1803b08f207fc37d8bd9033605240e986d5010e1c6c040833502ea01840a480870596069c0b88b9705da079c107822710ae215442c88731592247c727852b033202fc3a7403b802e001c0418009038607fc37d87810f0605c4026806103e6009c01c814d0ae22f3463888db11be17cc43988bd035631e4228867d03a600ac70c401998ce225a003c1a302e2005c004802701060064108800f03e615ec0158007010e00ec0308ca502e20844177802907b219541c38b970ae23cb40ab818911c207dc081889910e2084c48580c101b604fc1868b69016e20a409d403b802e00ac0078655004e0844177808303e61f345e1809911422dbc64e81690f0600e401d81c70ae203a406981f6806b0f6c6e7401980121e0c00c402980f62be40cc4019802e00ac0a680090072003c0418035002e009c0f9878102e207fc17680190ae2236c2d484930c6a34c4478887f04d619545cb84ab0af604bc0cc8c6101820f5c096801b03ba22b42e4817b03960ab40e24019801200d401c878103fe003c0b8814d002e009c809806111fe1f0404182ed0caa07cc2b88b9700323b1463f88e3173a1c7c38e888711e63a64024808f0bee17ec03a4019802e009c809806111fe1f04135865501062e5c0f98487092a018c00d85c902f635b40148c37010e32dc30e861b0f56074c023825d003205dc26e84d7047e164471140638ae2304460480d90bee17ec4718071110e030a024c64f0c96045c2ab8062806b00248098017004e07cc5cb8083009a003c01c8061029a015c2b885591d8e124432a8c7101fe236c63f85f711fe1c7c38e87c100c500a613581a502f6406200cc0cd1f6e1cd436b4017809201840ff80190052003c0418067006a005c65b861d0f5605f404382cb1ee21e040e9828302e21954102826080af1e040b84017819201847098039002e075409a804d03e6166c3c0845102e23b1c6fe8c78802f44b43da913f00ae03240e88f710402005c778859a806b01240ff801900ce07cc041801b006a17cc1808ca4806b01240ff801900ce07cc041803504221e0c01dc01b007215c40a687fc806b0edc5be805d227e1c0c38081ef0376032c0488173006a07b4084820d0b361e0c235803a809341840044029851207fc6e586fb009200a41db81d50232067c034413588ea04d20afc18f0105051e317808e825b0f7c0d840898bfe09a2032c03f03fd00ae0a580090f0604b41988161028e080c0328009005607cc02a8cd90bfe01840138b9701de100401c814d00e63aac18287a318862cf40d088db011101ce4668b2311a22e64478815e8057019410181470b9200ac00481f300e604b60b0812d166205760378008825b058409687cf001104b60d1815d0c363364096856b00b205840328061004e0bb40b881ff036a00240e08783001e00e40a68e8b02db12540b641b582c20ec467e415d82c222d40ff4065801206d403281610f0205c466f81f3036a01940b0815d19b217d4026856b0f9e009c1768b25001e06fc0378b3115fa07e628d816303fd06d600481a302e207cc02a804d00c217e46388ca481d717e463840a3912a03ac32d80a281d722543458689042a03aa078c0f11c36028a0d1c7810011019610180650297081c004411d829600e2068c0dd01b6012a053cb97010a012c0538070813b01540268061029a068a032c06503fd02262b885f51b22160c06980d080cb0cc40b08065001207cc01382ed00c2003c044838d0f9e2b1463d8cd90f0206d4218856b02e204743c18523007205340b6408980ca00240f98073804e0bb4030800f00aa404449d81f30f0600e42b888250f0219540b84065801205840328705042d01960b08073023a051c198808905c61c1c3e8806481131b74030878300aa07cc667894511ee25045ce88d10bf2009c19b801b05da197c0a380391d0615c40268fc703ea022466c40738dba05841058009042e015403081f3199e251447b80730bf201347418ca480e7009c19b801b05da05840f9865f028e1adc0fc8cd90f0217d42b58047199e251447b8943124225045ce88d100e602747e382bf01121d4401c854d093e170c26e421796860f14037420b8de607fa103c00103fd081638d8ff48407009c19b801a83eb1adc0fc41e788f201840b881490cfa021c0e9836683b7228c43841c7829a01340fa803883870b5404c8c62835b083c10e41ab870a0e743da8054823f058408f818e8027005400980ba834b17245ae40638356069403141a989261164123419d987a304a0a1c5ff0ad6050a0cdc6770cfa1adc49a41978ad6355c756418f8672021a07dc77301f502263158088831b182c0c7415d8f9e05720a7c5d70c4905062eb86208027175c00940158bae0052096c617035103ee3ba80fa811317d40a7401d803a022208dc11b1c8904963ba814081830374060404985120122056c01d0159007e00f812c80430084092410d804204320c5c333180d00de13e80368303181446a4007800e066a04cc007013105860038bec828f001c0a3414d800e0532037c00700dd055e00381568063001c018404b800e012a09ec0071b85048e0038d8c823b001c0c54113800e0b4a070c00706b902d60038e5a8127001c4b94091800e0d8a043c00713f9020e0038a4480cf)))) (q (q (ReplayFast.packedGroup 6 0x2bc4318029010e077c00f82a10372049c09d4029972e05c432e865b017a21440578021004e008c48e814b00c2088c01b806b04ea09c43a88c5b0aa603da012c1ff0066052c030800903e600842fc8171004a038c01c8c71009a009c02380870052006c6308c21007900a6004814b01c601840f980210bf205c401c8c71009a011c2e48479127a25540148c7d00b61444076867c808f00e40f9802103ea052400d86dd208e0902012c033001207cc01085f9029605c40308027172e084407082ef00462db44a0893b11b624740e988a301c600e40a680250ae23b1c5c18ddf09c2210c02681270252196c32e847901e202bc0ff81630cf604ec36e86b70e9a06e404382c700f9011617782c2807f17fc052879e807b0bb40d6403583061762019c00f0012052c00c857b00c2015c0f980212022251447b893b1146250c4908941121a240436f85f91f7604dc3c1814d004a30a4281843d092e3932000c001013900a6000814e804b000410440218002015200cc14b001e006400480610002015466c81f30bfe05c432a86df004e3cc43cf8941120223445aa8101000201540f98eab19b100660158001001e01540a580610dbe3364302879f128a23dc4a08b9d110206040268027001207cc00c808301ca021c3558785008d00660008cd9001e01540a580610dbe18143cf894111a2009c00481f301721004000805505da001c36f86050f3e251447b8941173a2e5c00c8785029a455401c4019874607947284007874a183c05980a88003000400383c103fe00fc0ae40078002001c00487cf0125001e0038001003200243e7802103fe00fc3c0811503820042010c03d0001006666c8027000e021c5cb800f001207cc2fa856b0f021e0c0b88039029a042a00bc0390ae2356c66c4007800201940008007001206fc10b806f16620ec428881f8800f07fc00781a302e219540718039172e01840008007001207cc1c6803d0ae2053466c82110062005c2fa80250352039c0ab88e103e2125400688fd119a242c06e80db004e1f04033810e800f05c401c8061000201340c28cd9029a3eb2000c009040e018400481f3000e33642b58083172e0004013802b05da17d40ff801904220e1c1ec8e45004234fc43f889b11e22fdc28380350816045c0468085059220bc034862b01bd00660ff80090002009c0f9800719b215ac1768083005617d40478061172e0d9400c8e450156008443f889b11b623c448e8077022e00a402882c9008a102c1ef812d107a2314095878300a207cc2fa81170ad62e5c01c814d1b4e37e43c081710ada124c0ec84e5187e076c2ed4021801207cc0038cd90ad6020c0108001004e2c8c4398581006630fa00cc0010056018400c887f11e224740418001004e0e64014c083001207cc0038cd90bea008400080270ad60bb4047865f0f3a1e0c2fa8b97007205346d380490aae338c15381070e99006601080090002009c04181ff0df606ac1cc836503e6001c66c856b05da00ac2fa808f00c22e5c32f879d164615bc2c0858308a20c2400c81710052013422d845300ea01fc083807d015a219c32e82130392094c02f813b17ea2424051402980421bec33b8001001207cc00386b703360c540a9851107de0dfc0a040198042000400486fb0e5e00645ec40218012081c00781a3001207cc00380830002009c0108060802f1b8423083f7002d00860b88cd90bea15ac5cb802b05da00a4047802111e201dc08b808500ba01c40318903002d01763e08b1f00b9008666c856b05da023c0148655172e23fc591811b02661f042b78581070e04e401080d710be084c0bc40478ad617d4176808f00ee2e5c01c814d1816369c2d4801b0a9a155c243804709b2114460188d710f6017407d8532811f02cc1cd8e4480bb07941cc8c3e806711440f5400180121e0c000400b8c5a051a000c039001207cc0038cd90ad6020c5cb814d0bea304400d808f0066084401883d903fe0004030878102e206bc0a8804d039a047c005808701e621fc44288c30cba2c8c45488f70712022c07a8e38806700240f9800719b217d42b5803901060534608801b076e00cc0b3806102be021c16581ff0df6017404f87810102074c0b886d3041e13841138f6310ad023e01c800903e6001c66c85f50ad6020c0a68c11172e003c047809102be021c0ff800100c2068c0b88655041e06a404c8095006102660b8820f0bea15ac5cb802901321b8c02488f311a221642c086651cf102660b8802900720b2c2b581310e3a059401c85f502e206a432a856b172e048c07988e1104a07c429988f307c2215c47e80db08c23b3c067409585f20bdc04a80970dc6200c03480430339025616582f905ee02bc04b8805008602540e981e11d5e01a405082b0812b06f43344091801e00e400481f3000e33642fa856b01060534608801b034605c432a81ff000201840488211006205b40124091869a00240f98007076e024402e913b219e0c6436e8081030e05040f68095017502460b8834d001e00240f9800719b217d42b583b7219e0c6405081d30b06240c584408f801207cc0038cd90bea00e40a68c1b00ad00ce00480070065022e301835280f715ac59188a90b06022c71c40699d9e01c43018de480cf15ac30089fa8017084400581cd0d3a04f40434063811e021403a813908c2) (ReplayFast.packedGroup 5 0x2e0a5865f010e07cc20080ef0046002c015803d07da011c0248045005200bc04d82e700b210b40d980148017008466c85ff0ae2084401881510016333c0449047007e250432e88db11e236ec468808b021a300a005cb97009e00840a88cd90bfe1b9c372800b0cba03d45c188e91152229c4688b9d11e225140ad9154802f013c0108b97007215c42008019029a006c2fc8c09067a036446d88e3173a191c823888711e61b9c3728f9700f2001c3d1400b809e00845cb86e50dce1b742b585f9166e065c421871b0e3e0e5c47486d300ea138400585d8802705c40068009001e19543c1804f0042052c01c800f0dbe07cc2fc8051023a006c0098030801b00240b8800d0f0600e40278021003e013400b8cd903e617fc638400d8296013c010800f0dbe00240f98783000200e40f9800d00360146027802120223394630404f82960182019cab31c4100a602d80290065011e1f48263008d00b6249802c80072ab40014049828a000a023ce870005011606a8002808305bc001403d9672000a006c00d0005001e00380fc807737dc00140379f06000a019cf17000500be18d800280570eac001402983fa000a013c1fb000500961a6800280470d24001401380060d241d581f316720fb47438f75005e0c8421680c50366004a00fc0030d6e041200ecb4d0005006600180c903c5005e0368002800f0bfc001c1a30296000c00481f3004e05840108b970106044c030817105da001c00c8cd90cbe073c2ff81971282250c4a382e911b2196c32e888112421ffc0558097015e213400b865d003e07a4092801d1d6d007e7428f45003b1c7409640178dca1b9c05640078012009c1768171029601840018083172e00840b081f301c600e42b88007001e005c4a0894310ea220445d890d108624847c9818b03323a6432d865d03a6007c026849102420074027808d01a2213c0638f6503d21a147a2401d809a074c007817100c2008436e86e50dce19f400e80a708a221440db85511012010425b401f9d320bb40cc8b97004211e433d867d0d6e1b740438eb7018e1c74046401d83a607a401d8678802f00240f980210006020c5cf8026800f19544f44003805600243c080330cbe05c400481f3029601840138b97004210042fc802519b2001c1b280e300720534638800315ce01ca001c14d007233642b580210bf22e5c635801706d615bc00190470566236c4788503032610f435882f10219000e37286e700a622c4232800301f205fc00e4007801207cc0128cd90ad600842fc814b02e201840138b9704220384177802307262db40228acf128224ec003891d0156196c32e888901e2)) (q (ReplayFast.packedGroup 4 0x1144113885716463882001c1ff009e00845cb84ab00163364003808302e2000c043815f041e00240f987830bfe00e4006879f1282250c440890d1242325460281590a52003c04680c7011200b4346400f800e020c1f08154801b052c0108007016a00243c18365010e057c5cb804f00421b943738039001633640f985ff000e020c0b8814d001a063403e8071100e20ec0218c1510ae050c03d81750101000e01080010016336435b801d00061b74228800903e617fc019400d82220082005c0210002001c0418171001207cc65285f90602002c00d80190099001600086dd003a01340b8800903e61e0c005803880032e5c010804f02e2003c00486df0caa07cc0008cd90bfe0224798879f05f20bdc22c84611282250c49d8005121a248414d88a3119204dc02584e5004217fc2b580350bbd00062bd80e30002021c010804f172e00240f980390ae205c400786550dbe002c0a680b10bf20acc0eb811d1e62393421e82f902d50006071804f0296008400481f3007215c400786df000e020c000814d008217e4608801a800f07fc00481f302e2003400980e30072001c026800b804203ac0274007809e00845cb81f3010e083c00b8cd9095600e4200814d0016006c19e80d918c2191c46f88e3173a3ab40c887fb110e321413d8f97000d) (q (ReplayFast.packedGroup 2 0x3882000c0210002009c002800b19b200240f9856b0bfe1e7c4a088d1001a009401b819500750036010804f172e00240f98005000e002c66c85ff0f3e2504001804d010605c400d8121194900160a5804f004205c4001800b19b2000400380830dba0014043815f00120044165820f03e619e433b85ff03a6) (ReplayFast.packedGroup 1 0xd18021009e05c4003808300163364001804d000a07fc004800103e6021c0af85ff0f3e25044a188d110b2248460a8c950962)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467552 : (runProg 6 (evenMask 217) (s2467552,get4 s2467552 0) p2467552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h48 h52 h53 h58 h59 h61 h63 h64 h91 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467552 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3341,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,(R Z4047 u63 63),Z894,Z894⟩,Z1587,Z2336⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3575,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4139 u63 63),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,Z2594⟩,⟨⟨Z557,Z3778,Z557,Z557⟩,Z1275,(R u6 Z1909 6),Z2787⟩,⟨⟨(R u7 Z700 7),Z3946,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z950 u91 91),Z4079,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1623,(R Z2377 u112 112)⟩,⟨⟨Z421,Z3619,Z421,Z421⟩,⟨(R u7 Z1124 7),(R Z4162 u60 60),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,Z2678⟩,⟨⟨Z581,Z3829,Z581,Z581⟩,(R Z1321 u122 122),Z1952,Z2833⟩,⟨⟨Z739,Z3971,Z739,Z739⟩,Z1497,Z2181,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z162,Z3446,Z162,Z162⟩,⟨Z996,(R Z4097 u53 53),Z996,Z996⟩,(R u1 Z1650 1),(R Z2433 u112 112)⟩,⟨⟨Z454,Z3660,Z454,Z454⟩,Z1168,Z1831,Z2694⟩,⟨⟨Z622,Z3876,Z622,Z622⟩,Z1387,(R u71 Z1999 71),Z2858⟩,⟨⟨(R u1 Z795 1),(R Z4005 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,Z2257,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3519,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,(R Z4118 u53 53),Z1043,Z1043⟩,Z1710,Z2547⟩,⟨⟨Z501,Z3722,Z501,Z501⟩,Z1204,Z1852,Z2765⟩,⟨⟨(R u70 Z664 70),Z3919,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1425 u91 91),Z2049,Z2902⟩,⟨⟨Z858,Z4028,Z858,Z858⟩,(R u27 Z1540 27),Z2304,(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z900 27),Z4052,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1595,(R u48 Z2343 48)⟩,⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),(R Z4150 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z563,Z3784,Z563,Z563⟩,Z1286,(R u6 Z1923 6),Z2792⟩,⟨⟨(R u7 Z706 7),Z3954,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1483,(R (R Z2143 u44 44) u58 58),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3413,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z975 u52 52),Z4084,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1629,Z2382⟩,⟨⟨Z428,Z3629,Z428,Z428⟩,⟨(R u71 Z1139 71),(R (R Z4166 u60 60) u63 63),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1798,Z2682⟩,⟨⟨Z599,Z3835,Z599,Z599⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1968 7),Z2838⟩,⟨⟨(R u48 Z752 48),Z3975,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1505,(R (R Z2191 u44 44) u59 59),Z3199⟩⟩,⟨⟨⟨Z188,Z3475,Z188,Z188⟩,⟨Z1001,Z4102,Z1001,Z1001⟩,(R u65 Z1670 65),(R u48 Z2450 48)⟩,⟨⟨Z463,Z3670,Z463,Z463⟩,Z1178,Z1838,Z2698⟩,⟨⟨(R Z630 u69 69),Z3881,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,(R u71 Z2004 71),Z2875⟩,⟨⟨Z814,(R Z4013 u63 63),Z814,Z814⟩,Z1526,Z2264,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),(R Z4122 u63 63),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z524 u91 91),Z3737,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1213,Z1879,Z2770⟩,⟨⟨(R u70 Z673 70),Z3927,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,(R u57 Z2067 57),Z2907⟩,⟨⟨Z868,Z4034,Z868,Z868⟩,Z1562,(R (R Z2323 u105 105) u125 125),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z4057,Z911,Z911⟩,(R Z1612 u64 64),Z2360⟩,⟨⟨(R u1 Z382 1),Z3598,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4154,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,(R u123 Z2625 123)⟩,⟨⟨Z569,Z3791,Z569,Z569⟩,(R Z1294 u58 58),(R u70 Z1940 70),Z2797⟩,⟨⟨(R u71 Z721 71),Z3960,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2161,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3432,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z4088,Z981,Z981⟩,Z1636,(R u48 Z2387 48)⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,(R u71 Z1148 71),Z1812,Z2686⟩,⟨⟨Z607,Z3841,Z607,Z607⟩,Z1375,(R u7 Z1976 7),Z2844⟩,⟨⟨Z768,Z3980,Z768,Z768⟩,Z1511,(R Z2196 u59 59),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3495,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4107,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1693,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z472,Z3710,Z472,Z472⟩,Z1190,Z1842,Z2742⟩,⟨⟨(R u6 Z644 6),Z3904,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,Z2017,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4018,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,(R Z2271 u112 112),Z3299⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3563,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),(R Z4127 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2580⟩,⟨⟨Z528,Z3759,Z528,Z528⟩,(R u57 Z1225 57),Z1886,(R Z2778 u53 53)⟩,⟨⟨(R u70 Z679 70),(R Z3933 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),(R u57 Z2076 57),Z2911⟩,⟨⟨Z876,Z4038,Z876,Z876⟩,Z1570,(R (R Z2328 u105 105) u125 125),Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4061,Z928,Z928⟩,Z1616,Z2365⟩,⟨⟨(R u65 Z396 65),Z3614,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),(R Z4158 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1773,Z2674⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1947 70),Z2805⟩,⟨⟨(R u71 Z729 71),Z3967,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,(R (R Z2167 u105 105) u122 122),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3439,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z4092,Z990,Z990⟩,Z1640,Z2421⟩,⟨⟨Z448,Z3653,Z448,Z448⟩,(R u71 Z1155 71),(R (R Z1823 u44 44) u52 52),Z2690⟩,⟨⟨Z613,Z3868,Z613,Z613⟩,(R u27 Z1380 27),(R u71 Z1991 71),Z2853⟩,⟨⟨(R Z789 u112 112),Z3995,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1516,(R Z2218 u105 105),(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3510,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4113,Z1035,Z1035⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨(R u27 Z484 27),Z3716,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1196,Z1848,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3913,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R u48 Z2028 48),Z2896⟩,⟨⟨Z850,Z4022,Z850,Z850⟩,(R u27 Z1535 27),(R Z2297 u61 61),Z3308⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3569,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4133,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3763,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 (R u27 Z1232 27) 57),Z1895,Z2783⟩,⟨⟨(R u7 Z691 7),(R Z3938 u63 63),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z884,(R Z4043 u53 53),Z884,Z884⟩,(R Z1582 u91 91),(R u48 Z2332 48),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3351,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z4049,Z895,Z895⟩,Z1589,(R u48 Z2340 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3577,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4147,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,Z2606⟩,⟨⟨Z560,Z3780,Z560,Z560⟩,Z1280,(R u6 Z1912 6),Z2788⟩,⟨⟨(R u7 Z701 7),Z3948,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2140 u44 44) u58 58),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3405,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4080,Z951,Z951⟩,Z1626,(R Z2378 u112 112)⟩,⟨⟨Z424,Z3620,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4163,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1795,Z2679⟩,⟨⟨Z586,Z3830,Z586,Z586⟩,(R u27 Z1325 27),Z1958,Z2834⟩,⟨⟨(R u48 Z743 48),Z3972,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1499,Z2183,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z163,Z3456,Z163,Z163⟩,⟨Z997,Z4098,Z997,Z997⟩,(R u1 Z1656 1),(R u48 Z2437 48)⟩,⟨⟨Z457,Z3661,Z457,Z457⟩,Z1172,Z1833,Z2695⟩,⟨⟨Z625,Z3877,Z625,Z625⟩,Z1389,(R u71 Z2000 71),Z2859⟩,⟨⟨(R u1 Z798 1),(R Z4009 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,Z2258,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3521,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4119,Z1045,Z1045⟩,Z1715,Z2548⟩,⟨⟨Z507,Z3724,Z507,Z507⟩,Z1207,Z1857,Z2766⟩,⟨⟨(R u70 Z667 70),Z3920,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u91 91),(R Z2059 u112 112),Z2903⟩,⟨⟨Z860,(R Z4029 u60 60),Z860,Z860⟩,(R u27 Z1545 27),Z2306,(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z4053,Z902,Z902⟩,(R Z1609 u64 64),(R u48 Z2345 48)⟩,⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4151,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z565,Z3786,Z565,Z565⟩,(R Z1291 u58 58),(R u6 Z1924 6),Z2793⟩,⟨⟨(R u71 Z714 71),Z3955,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1484,Z2154,(R u123 Z3084 123)⟩⟩,⟨⟨⟨Z88,Z3415,Z88,Z88⟩,⟨(R Z976 u52 52),(R Z4085 u53 53),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1633,(R u48 Z2383 48)⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,⟨(R u71 Z1142 71),(R Z4167 u63 63),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2683⟩,⟨⟨(R Z601 u5 5),Z3837,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1971 7),Z2840⟩,⟨⟨(R u48 Z755 48),Z3976,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1508,(R (R Z2193 u44 44) u59 59),Z3200⟩⟩,⟨⟨⟨Z189,Z3479,Z189,Z189⟩,⟨Z1002,Z4103,Z1002,Z1002⟩,(R u65 Z1673 65),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z466,Z3690,Z466,Z466⟩,Z1181,Z1839,Z2699⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,Z1414,Z2005,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z821 65),(R Z4014 u63 63),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2265,Z3291⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z4123,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1721,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z525 u91 91),Z3739,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1214,Z1880,Z2771⟩,⟨⟨(R u70 Z674 70),Z3928,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1449,(R u57 Z2070 57),Z2908⟩,⟨⟨Z872,Z4035,Z872,Z872⟩,Z1563,(R (R Z2325 u105 105) u125 125),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z913 27),(R Z4058 u53 53),(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1613 u64 64),Z2361⟩,⟨⟨(R u1 Z385 1),Z3602,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),(R Z4155 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,(R u123 Z2638 123)⟩,⟨⟨Z574,Z3792,Z574,Z574⟩,(R Z1295 u58 58),(R u70 Z1941 70),Z2800⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R (R Z2164 u105 105) u122 122),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3433,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,(R Z4089 u63 63),Z984,Z984⟩,Z1637,(R u48 Z2389 48)⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,(R u71 Z1150 71),(R (R Z1820 u44 44) u52 52),Z2687⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,(R u27 Z1376 27),(R u7 Z1977 7),Z2845⟩,⟨⟨Z771,Z3984,Z771,Z771⟩,Z1512,(R u123 Z2202 123),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3496,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4108 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1695,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z474,Z3712,Z474,Z474⟩,Z1191,Z1843,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,(R u48 Z2019 48),Z2890⟩,⟨⟨Z845,Z4019,Z845,Z845⟩,Z1532,(R Z2272 u112 112),Z3301⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3564,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4128,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,Z2583⟩,⟨⟨Z532,Z3760,Z532,Z532⟩,(R u57 Z1226 57),Z1889,Z2780⟩,⟨⟨Z682,(R Z3934 u60 60),Z682,Z682⟩,Z1456,(R u57 Z2078 57),(R u57 Z2926 57)⟩,⟨⟨Z878,Z4039,Z878,Z878⟩,Z1575,Z2329,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,(R Z4062 u63 63),Z931,Z931⟩,Z1618,Z2372⟩,⟨⟨(R u65 Z399 65),Z3615,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),(R (R Z4159 u53 53) u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,Z2675⟩,⟨⟨Z578,Z3826,Z578,Z578⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1949 70),Z2806⟩,⟨⟨(R u71 Z730 71),Z3968,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1493,(R (R Z2168 u105 105) u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3441,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z4093,Z992,Z992⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z450,Z3654,Z450,Z450⟩,(R u71 Z1156 71),(R (R Z1824 u44 44) u52 52),Z2691⟩,⟨⟨Z616,Z3873,Z616,Z616⟩,(R u27 Z1381 27),(R u71 Z1993 71),Z2854⟩,⟨⟨(R Z790 u112 112),Z3997,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1517,Z2251,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4114,Z1037,Z1037⟩,Z1704,(R u57 Z2502 57)⟩,⟨⟨(R u27 Z490 27),Z3718,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1198,Z1849,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3914,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1422 u91 91),Z2034,Z2898⟩,⟨⟨Z852,Z4023,Z852,Z852⟩,Z1536,Z2298,(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3570,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4134,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3764,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1234 57),(R Z1900 u69 69),Z2784⟩,⟨⟨(R u7 Z694 7),Z3941,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),Z2117,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z886,Z4044,Z886,Z886⟩,(R Z1583 u91 91),(R u48 Z2333 48),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4050,Z896,Z896⟩,Z1590,(R u48 Z2341 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3578,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),(R Z4148 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,Z2607⟩,⟨⟨Z561,Z3782,Z561,Z561⟩,Z1281,(R u6 Z1918 6),Z2790⟩,⟨⟨(R u7 Z703 7),Z3952,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R (R Z2141 u44 44) u58 58),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3410,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,Z4081,Z963,Z963⟩,Z1627,(R Z2379 u112 112)⟩,⟨⟨Z425,Z3625,Z425,Z425⟩,⟨(R u7 Z1129 7),(R Z4164 u63 63),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1796,Z2680⟩,⟨⟨Z590,Z3831,Z590,Z590⟩,(R u27 Z1330 27),(R u7 Z1962 7),Z2835⟩,⟨⟨(R u48 Z749 48),(R Z3973 u60 60),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1500,Z2185,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3469,Z164,Z164⟩,⟨Z998,(R Z4099 u60 60),Z998,Z998⟩,(R u1 Z1659 1),(R u48 Z2439 48)⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,Z1174,Z1836,Z2696⟩,⟨⟨(R Z627 u69 69),Z3878,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1392,(R u71 Z2002 71),Z2862⟩,⟨⟨(R u1 Z800 1),(R Z4010 u60 60),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1523,Z2259,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3522,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,(R Z4120 u60 60),Z1048,Z1048⟩,Z1716,Z2560⟩,⟨⟨Z513,Z3733,Z513,Z513⟩,Z1210,(R (R Z1875 u5 5) u53 53),Z2767⟩,⟨⟨(R u70 Z668 70),Z3925,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R Z2061 u112 112),Z2905⟩,⟨⟨Z863,(R Z4031 u63 63),Z863,Z863⟩,(R u27 Z1546 27),Z2311,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4054,Z905,Z905⟩,(R Z1610 u64 64),Z2346⟩,⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),(R Z4152 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z566,Z3787,Z566,Z566⟩,(R Z1292 u58 58),(R u70 Z1935 70),Z2794⟩,⟨⟨(R u71 Z717 71),Z3958,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,Z2156,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3417,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u52 52),Z4086,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1634,(R u48 Z2384 48)⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,(R u71 Z1144 71),Z1800,Z2684⟩,⟨⟨(R Z602 u5 5),Z3839,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1347 27) u59 59),(R u7 Z1973 7),Z2841⟩,⟨⟨(R u48 Z758 48),(R Z3977 u63 63),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1509,(R (R Z2194 u44 44) u59 59),Z3204⟩⟩,⟨⟨⟨Z190,Z3488,Z190,Z190⟩,⟨Z1003,Z4104,Z1003,Z1003⟩,(R u65 Z1679 65),(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨Z468,Z3707,Z468,Z468⟩,Z1184,Z1840,Z2729⟩,⟨⟨(R u6 Z635 6),Z3901,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2011,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4015,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,Z2269,Z3292⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3547,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4125,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1722,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z526 u91 91),Z3756,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),Z1881,(R Z2776 u53 53)⟩,⟨⟨(R u70 Z676 70),(R Z3930 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R u57 Z2072 57),Z2909⟩,⟨⟨Z873,Z4036,Z873,Z873⟩,Z1564,(R Z2326 u125 125),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z916 27),Z4059,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1614,Z2362⟩,⟨⟨(R u1 Z386 1),Z3610,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4156,Z1105,Z1105⟩,Z1763,(R u123 Z2640 123)⟩,⟨⟨Z575,Z3816,Z575,Z575⟩,Z1307,(R u70 Z1944 70),Z2801⟩,⟨⟨(R u71 Z726 71),Z3965,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R Z2165 u105 105),Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3434,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,Z4090,Z985,Z985⟩,Z1638,Z2393⟩,⟨⟨Z442,Z3651,Z442,Z442⟩,(R u71 Z1152 71),(R Z1821 u44 44),Z2688⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,(R u27 Z1377 27),(R u7 Z1978 7),Z2846⟩,⟨⟨Z777,Z3989,Z777,Z777⟩,Z1513,(R u123 Z2206 123),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3508,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,(R Z4110 u60 60),Z1032,Z1032⟩,Z1696,(R u57 Z2490 57)⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,Z1193,Z1846,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3908,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1419,(R u48 Z2022 48),Z2892⟩,⟨⟨Z847,Z4020,Z847,Z847⟩,Z1533,(R Z2274 u112 112),Z3303⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3566,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),(R Z4129 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,Z2586⟩,⟨⟨Z538,Z3761,Z538,Z538⟩,(R u57 (R u27 Z1229 27) 57),Z1890,Z2781⟩,⟨⟨Z686,Z3936,Z686,Z686⟩,Z1457,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z880,Z4041,Z880,Z880⟩,Z1576,(R u48 Z2330 48),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4077,Z937,Z937⟩,Z1621,Z2374⟩,⟨⟨(R u65 Z405 65),Z3616,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),(R Z4160 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,Z2676⟩,⟨⟨Z579,Z3827,Z579,Z579⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1950 70),Z2812⟩,⟨⟨(R u71 Z732 71),(R Z3969 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1494,(R Z2169 u122 122),Z3158⟩⟩,⟨⟨⟨Z141,Z3443,Z141,Z141⟩,⟨Z993,Z4095,Z993,Z993⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z451,Z3656,Z451,Z451⟩,Z1158,(R (R Z1825 u44 44) u52 52),Z2692⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,(R u27 Z1383 27),(R u71 Z1994 71),Z2855⟩,⟨⟨(R Z791 u112 112),Z4001,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1518,Z2252,Z3245⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3515,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4116,Z1039,Z1039⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨(R u27 Z493 27),Z3719,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1200,Z1850,Z2753⟩,⟨⟨Z656,Z3915,Z656,Z656⟩,(R Z1423 u91 91),Z2038,Z2899⟩,⟨⟨Z854,Z4025,Z854,Z854⟩,Z1537,(R Z2299 u61 61),(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3572,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4137 u60 60),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z553 u44 44),Z3775,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1235 57),(R Z1901 u69 69),Z2785⟩,⟨⟨(R u7 Z695 7),Z3942,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1477 u89 89) u125 125),Z2126,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z889,(R Z4045 u60 60),Z889,Z889⟩,(R Z1585 u91 91),Z2334,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4051,Z898,Z898⟩,Z1593,(R u48 Z2342 48)⟩,⟨⟨Z368,Z3579,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4149,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2613⟩,⟨⟨Z562,Z3783,Z562,Z562⟩,Z1283,(R u6 Z1920 6),Z2791⟩,⟨⟨(R u7 Z704 7),Z3953,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,(R Z2142 u58 58),(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3412,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z973 u52 52),Z4083,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1628,(R Z2381 u112 112)⟩,⟨⟨Z427,Z3627,Z427,Z427⟩,⟨(R u7 Z1130 7),(R Z4165 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1797,Z2681⟩,⟨⟨Z596,Z3833,Z596,Z596⟩,(R (R u27 Z1344 27) u59 59),(R u7 Z1965 7),Z2836⟩,⟨⟨Z751,(R Z3974 u60 60),Z751,Z751⟩,Z1502,Z2188,Z3198⟩⟩,⟨⟨⟨Z187,Z3472,Z187,Z187⟩,⟨Z999,(R Z4101 u63 63),Z999,Z999⟩,Z1661,(R u48 Z2444 48)⟩,⟨⟨Z460,Z3666,Z460,Z460⟩,Z1176,Z1837,Z2697⟩,⟨⟨(R Z628 u69 69),Z3879,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,(R u71 Z2003 71),Z2863⟩,⟨⟨(R u1 Z802 1),Z4011,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2263,Z3257⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4121,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1718,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z521 u91 91),Z3735,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1212,(R (R Z1876 u5 5) u53 53),Z2768⟩,⟨⟨(R u70 Z670 70),Z3926,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,(R Z2063 u112 112),Z2906⟩,⟨⟨Z866,Z4032,Z866,Z866⟩,(R Z1558 u63 63),Z2317,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z907 27),Z4056,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1611 u64 64),Z2348⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),(R Z4153 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z567,Z3789,Z567,Z567⟩,(R Z1293 u58 58),(R u70 Z1938 70),Z2796⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2158,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,(R Z4087 u60 60),Z978,Z978⟩,Z1635,(R u48 Z2386 48)⟩,⟨⟨Z434,Z3635,Z434,Z434⟩,(R u71 Z1146 71),Z1803,Z2685⟩,⟨⟨(R Z604 u5 5),Z3840,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R u27 Z1348 27) u59 59),(R u7 Z1974 7),Z2843⟩,⟨⟨Z760,(R Z3978 u63 63),Z760,Z760⟩,Z1510,(R (R Z2195 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3491,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4106,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z469,Z3708,Z469,Z469⟩,Z1186,Z1841,Z2736⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R u48 Z2016 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4016,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,(R Z2270 u112 112),Z3294⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3550,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4126,Z1057,Z1057⟩,Z1724,Z2579⟩,⟨⟨Z527,Z3758,Z527,Z527⟩,(R u57 Z1223 57),Z1884,(R Z2777 u53 53)⟩,⟨⟨(R u70 Z677 70),Z3932,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R u57 Z2074 57),Z2910⟩,⟨⟨Z875,Z4037,Z875,Z875⟩,Z1569,(R (R Z2327 u105 105) u125 125),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,(R Z4060 u60 60),Z925,Z925⟩,Z1615,Z2363⟩,⟨⟨Z391,Z3613,Z391,Z391⟩,⟨Z1110,(R Z4157 u63 63),Z1110,Z1110⟩,Z1769,(R Z2643 u113 113)⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,Z1312,(R u70 Z1946 70),Z2802⟩,⟨⟨(R u71 Z727 71),Z3966,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R (R Z2166 u105 105) u122 122),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3437,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z4091,Z986,Z986⟩,Z1639,Z2420⟩,⟨⟨Z443,Z3652,Z443,Z443⟩,(R u71 Z1153 71),(R Z1822 u52 52),Z2689⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,(R u27 Z1378 27),(R u71 Z1988 71),Z2847⟩,⟨⟨(R Z787 u112 112),Z3991,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1514,(R u123 Z2216 123),(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,(R Z4112 u63 63),Z1034,Z1034⟩,Z1698,(R u57 Z2496 57)⟩,⟨⟨Z481,Z3715,Z481,Z481⟩,Z1194,Z1847,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3912,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,(R u48 Z2025 48),Z2893⟩,⟨⟨Z849,Z4021,Z849,Z849⟩,Z1534,Z2276,Z3305⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3568,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),(R Z4131 u63 63),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3762,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 (R u27 Z1231 27) 57),Z1892,Z2782⟩,⟨⟨(R u7 Z688 7),(R Z3937 u63 63),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨⟨Z882,Z4042,Z882,Z882⟩,(R Z1581 u91 91),(R u48 Z2331 48),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z949 u91 91),Z4078,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1622,(R Z2376 u112 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3617,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),(R (R Z4161 u53 53) u63 63),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,Z2677⟩,⟨⟨Z580,Z3828,Z580,Z580⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1951 70),Z2813⟩,⟨⟨Z735,(R Z3970 u53 53),Z735,Z735⟩,Z1496,Z2170,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,⟨Z995,Z4096,Z995,Z995⟩,(R u1 Z1649 1),(R Z2430 u112 112)⟩,⟨⟨Z453,Z3658,Z453,Z453⟩,Z1163,Z1828,Z2693⟩,⟨⟨Z619,Z3875,Z619,Z619⟩,Z1386,(R u71 Z1997 71),Z2857⟩,⟨⟨Z792,Z4003,Z792,Z792⟩,Z1519,Z2253,Z3247⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3517,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4117,Z1041,Z1041⟩,Z1707,Z2541⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,Z1202,Z1851,Z2764⟩,⟨⟨(R u70 Z661 70),Z3918,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1424 u91 91),Z2043,Z2900⟩,⟨⟨Z856,(R Z4027 u53 53),Z856,Z856⟩,(R u27 Z1539 27),(R Z2301 u61 61),(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3574,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,(R Z2593 u122 122)⟩,⟨⟨Z554,Z3776,Z554,Z554⟩,Z1269,Z1905,Z2786⟩,⟨⟨(R u7 Z697 7),Z3944,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2135,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z892,Z4046,Z892,Z892⟩,(R Z1586 u91 91),Z2335,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467552 ok2467552)
