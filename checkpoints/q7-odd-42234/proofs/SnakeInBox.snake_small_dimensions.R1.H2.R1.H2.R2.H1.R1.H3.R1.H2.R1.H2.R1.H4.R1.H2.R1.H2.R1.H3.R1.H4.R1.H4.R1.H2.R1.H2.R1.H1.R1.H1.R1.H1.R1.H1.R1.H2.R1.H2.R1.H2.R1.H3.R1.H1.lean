import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2173072 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1085497268139327664) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 12483338298) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 136903762043081)) (node (node (lf 647199) (lf 3244303) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 12080021521) (lf 101716705222821) (lf 101716705222821)) (lf 97926090784102505085681668) (lf 123710025195679)) (node (node (lf 47830836371475) (lf 3506487) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 196819964190790)) (node (node (lf 10478020867438799962132) (lf 3473761) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 136901614280857) (lf 126458870415456) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 132507057873069))) (node (node (node (lf 73733) (lf 136904768684216) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 15436128358) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196232862) (lf 9150593986187708924056)) (node (node (lf 663569) (lf 3408153) (lf 663569) (lf 663569)) (node (lf 1342104577880981547) (lf 15301640209) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 56629748359235) (lf 9371954918371161129118)) (node (node (lf 1261025489527685140) (lf 3522881) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 91882494582086001678942224) (lf 136351925076026) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314768067) (lf 1071983720075411622)) (node (node (lf 2080595991) (lf 3178861) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648939) (lf 17047568510) (lf 103916399648939) (lf 103916399648939)) (lf 14698586323) (lf 62129856897103))) (node (node (node (lf 1630343) (lf 17114710206) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 12080021511) (lf 2751782947) (lf 2751782947)) (lf 106115691323553) (lf 14698586269)) (node (node (lf 14161207443) (lf 3391779) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 109961363914776) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 15101272225)) (node (node (lf 119309428007061) (lf 3424585) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 128108474212521)) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 14295916693) (lf 140203907735759))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 1035923583082487942) (lf 15301640199) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 117108257235091) (lf 3244331) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 1477220814650114056) (lf 195720318328868)) (node (node (lf 102814874558611) (lf 3473749) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571364) (lf 119861129461846) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966989007) (lf 131407411962027)) (node (node (lf 106113677893785) (lf 3473791) (lf 106113677893785) (lf 106113677893785)) (lf 12953559213) (lf 122610110881943) (lf 62129856716849)))) (node (node (node (node (lf 9518817198302440767492) (lf 15168323762) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 13422862408) (lf 1351717) (lf 1351717)) (lf 96114251527134608856825886) (lf 123709622493337)) (node (node (lf 1695889) (lf 3391763) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 12885426193) (lf 128105521160357) (lf 128105521160357)) (lf 125907571876035) (lf 140202833862863)) (node (node (lf 87421443301523) (lf 3440955) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 131407277777123)) (node (node (lf 1286299) (lf 3375461) (lf 1286299) (lf 1286299)) (node (lf 136901614182553) (lf 139653010145376) (lf 136901614182553) (lf 136901614182553)) (lf 114912858317001) (lf 15906726093))) (node (node (node (lf 1122437) (lf 745531) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 16107217008) (lf 125905692565667) (lf 125905692565667)) (lf 35738356162593) (lf 14967070923)) (node (node (lf 1712273) (lf 3522841) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 1916945) (lf 102815948431523) (lf 102815948431523)) (lf 47834057990211) (lf 53332689952801)) (node (node (lf 88520954929301) (lf 3490115) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 117660629778496) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 128108608659625)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 14430134467) (lf 69826438291535))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912548903) (lf 12885426183) (lf 6912548903) (lf 6912548903)) (lf 869299194305118368) (lf 1843413)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 123155503644696) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 15772459235)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 169328817643556) (lf 131954818023496) (lf 169328817643556) (lf 169328817643556)) (lf 1695823) (lf 136904835670185)) (node (node (lf 53330676293663) (lf 3539321) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 14295802005) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 1916935) (lf 22542605918217) (lf 22542605918217)) (lf 15235375299) (lf 69825498701855)) (node (node (lf 117110136316053) (lf 3260721) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (lf 128106595147973) (lf 128108474425541)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 15705227350) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 8264866511433774596240) (lf 1089543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7084401006900703232156) (lf 8191327264458147414166) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204359) (lf 3080313) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 14362386518) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117039) (lf 136904298930377)) (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 14227767313) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377215173) (lf 122610245099679)) (node (node (lf 711652314142883974) (lf 3309885) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416622121) (lf 116560715481146) (lf 35737416622121) (lf 35737416622121)) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3506533) (lf 12684861589) (lf 12684861589)) (node (lf 1116994424494424216) (lf 136354743648356) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 132505178579145) (lf 132507057823917))) (node (node (node (lf 1105927) (lf 2089087) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 17046741118) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047702560) (lf 14698504347)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 16643981329) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 1585320401457250336)) (node (node (lf 119307817394327) (lf 3342661) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 126456722931776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315497029) (lf 136904835915977)) (node (node (lf 14966595743) (lf 3441009) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 8043744303020015894674) (lf 13503584176538181550126))) (node (node (node (lf 7379382255801213173892) (lf 3227907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 14227767303) (lf 6912598055) (lf 6912598055)) (lf 1597507) (lf 1745101)) (node (node (lf 46732801122323) (lf 3309863) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 131951596797976) (lf 11879686315) (lf 11879686315)) (lf 8486466157489704943750) (lf 15504007363)) (node (node (lf 32437539397651) (lf 3391821) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387141674136010772) (lf 119860995244116) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7449747535) (lf 9150634525732254580904)) (node (node (lf 53330676293657) (lf 3219847) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665325) (lf 188022797295686) (lf 140203773452463))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 1333091880732508168) (lf 16643981319) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 55530236715075) (lf 69825364418639)) (node (node (lf 7822230220957683957892) (lf 3424565) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 981886983952629915) (lf 3539287) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 20804255766) (lf 123159932829786) (lf 20804255766) (lf 20804255766)) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 999917328870719638) (lf 132507192107185)))) (node (node (node (node (lf 1597587) (lf 16712007896) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 15033475168) (lf 55528894308389) (lf 55528894308389)) (lf 864796144299262110) (lf 9150593986187843240136)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 14630469649) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670172895966150788) (lf 140202699579551)) (node (node (lf 18143619768341) (lf 3408193) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695672361) (lf 125356808634426) (lf 62125695672361) (lf 62125695672361)) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 2214846491) (lf 3424615) (lf 2214846491) (lf 2214846491)) (node (lf 4094124075) (lf 136354877866086) (lf 4094124075) (lf 4094124075)) (lf 8855378520966094717072) (lf 15906676909))) (node (node (node (lf 581639) (lf 69826438225983) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 10200743943) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691421873) (lf 15101288661)) (node (node (lf 12013707411) (lf 3211553) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 92369177608216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 15101321425)) (node (node (lf 88520954912905) (lf 3260743) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550840499) (lf 139650862661696) (lf 12550840499) (lf 12550840499)) (lf 1679563) (lf 132506789388489)) (node (node (lf 12819095703) (lf 3539313) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 186922681532436) (lf 132507192090799))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 53332690034775)) (node (node (lf 46732801187861) (lf 3457321) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 102265856147496) (lf 11879686309) (lf 11879686309)) (lf 44535120453641) (lf 8634112179769926238370)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995749) (lf 15705210964) (lf 103915996995749) (lf 103915996995749)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 106113677910173) (lf 3416479) (lf 106113677910173) (lf 106113677910173)) (lf 12685107357) (lf 1540282755446259734) (lf 9372022478413690945710))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 10200743953) (lf 101716705222823) (lf 101716705222823)) (lf 46734412161093) (lf 105785658223678075989245982)) (node (node (lf 2080579607) (lf 3359031) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 128107668906181) (lf 1062975421309026468)) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (node (lf 106115288703129) (lf 131956025983066) (lf 106115288703129) (lf 106115288703129)) (lf 62127843434569) (lf 1639370194458083372)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 8523358271) (lf 119311441764505) (lf 1085498367919587504))))) (node (node (node (node (node (lf 286739) (lf 1859795) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 12885426181) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 119311441666201)) (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 12080783412) (lf 97318121808009) (lf 97318121808009)) (lf 97926681079912863791333380) (lf 123710025162959)) (node (node (lf 5838659603) (lf 3522871) (lf 5838659603) (lf 5838659603)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 196819964190758)) (node (node (lf 10805813403) (lf 3490145) (lf 10805813403) (lf 10805813403)) (node (lf 106115288604825) (lf 15705309280) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 15906726117))) (node (node (node (lf 172037) (lf 136904768684216) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 1916933) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 1794139)) (node (node (lf 1187977) (lf 3424537) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 15302008932) (lf 96218878664867) (lf 96218878664867)) (lf 47834058006599) (lf 9371954918370892693662)) (node (node (lf 1261021641035644936) (lf 3547567) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106114751783081) (lf 139650460008506) (lf 106114751783081) (lf 106114751783081)) (lf 981897982156300482) (lf 132506789404901)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 136355548954736) (lf 105015911276715) (lf 105015911276715)) (lf 14295916739) (lf 62129856897071))) (node (node (node (lf 1122313) (lf 17114579134) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 12080701492) (lf 56627600613411) (lf 56627600613411)) (lf 106115557171377) (lf 1794253)) (node (node (lf 12013756563) (lf 3522851) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 15101206689)) (node (node (lf 6789122479188201341064) (lf 3457353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 837768498751226002) (lf 125357748158536) (lf 837768498751226002) (lf 837768498751226002)) (lf 1679557) (lf 136905372803273)) (node (node (lf 53328528793629) (lf 3449251) (lf 53328528793629) (lf 53328528793629)) (lf 35738221977629) (lf 117112149942421) (lf 140203907735727))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583015338118) (lf 15301927012) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14161600707) (lf 69825498701911)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 1477224663142154248) (lf 195719848296484)) (node (node (lf 120409073885339) (lf 3490133) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 123159664394326) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040730831) (lf 131407411765419)) (node (node (lf 123708011454621) (lf 3506559) (lf 123708011454621) (lf 123708011454621)) (lf 12953559197) (lf 118211661586583) (lf 62129722499121)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 14227767301) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 136903762026697)) (node (node (lf 1302663) (lf 3522835) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 12886089792) (lf 128104447385737) (lf 128104447385737)) (lf 117111747289283) (lf 140202833862815)) (node (node (lf 118207768879251) (lf 3178813) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 128108608643271)) (node (node (lf 10805813397) (lf 3391845) (lf 10805813397) (lf 10805813397)) (node (lf 864792845361676440) (lf 126459138850916) (lf 864792845361676440) (lf 864792845361676440)) (lf 123709085573321) (lf 15906726061))) (node (node (node (lf 1220741) (lf 207816154103866) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 16643981317) (lf 125906229436579) (lf 125906229436579)) (lf 35738221944865) (lf 14967070875)) (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 1917073) (lf 129204227498147) (lf 129204227498147)) (lf 56630151012419) (lf 193520556818512)) (node (node (lf 101715094462613) (lf 3178821) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 119859653066816) (lf 132503030833321) (lf 132503030833321)) (lf 5167996997) (lf 136905372803303)) (node (node (lf 10805829787) (lf 3342703) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 14430134419) (lf 69826438291503))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436131) (lf 12886007872) (lf 3154436131) (lf 3154436131)) (lf 869299194305052832) (lf 15101239453)) (node (node (lf 29138736029715) (lf 3309861) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 7896134315035445444742) (lf 15369789635)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 169328817643540) (lf 136352864600136) (lf 169328817643540) (lf 169328817643540)) (lf 5436465227) (lf 9150666052579048063176)) (node (node (lf 35736342732825) (lf 3162491) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 972894631594852500) (lf 140203773485263))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 1917063) (lf 26940786663433) (lf 26940786663433)) (lf 8338874188302428700867) (lf 52232909938767)) (node (node (lf 117110136348821) (lf 3309873) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 15704850472) (lf 3288719399) (lf 3288719399)) (lf 110514274869385) (lf 130307497681061)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228177943) (lf 131955757547606) (lf 4228177943) (lf 4228177943)) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 8265006124671624773776) (lf 1106053) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1564735) (lf 999917878962176150) (lf 1657386792661942320)))) (node (node (node (node (lf 1335431) (lf 3080313) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 14630469637) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 123709622395033)) (node (node (lf 1695903) (lf 3277077) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 14228267092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 963857191877664902) (lf 3277119) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62125695688745) (lf 117660227125306) (lf 62125695688745) (lf 62125695688745)) (lf 129206509478091) (lf 131407143526599)) (node (node (lf 1286293) (lf 3539301) (lf 1286293) (lf 1286293)) (node (lf 1116998273120665752) (lf 139653278580836) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132506252353741) (lf 16175177933))) (node (node (node (lf 73735) (lf 8523735135) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 1187847) (lf 125906229502117) (lf 125906229502117)) (lf 1441187619047604256) (lf 122610245066907)) (node (node (lf 1234000593027235859) (lf 3326235) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129205167055019) (lf 16644186232) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 1585320401457250336)) (node (node (lf 101715094462601) (lf 3162439) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855234388183685070992) (lf 15705047104) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12249124497688531386436) (lf 136904835915945)) (node (node (lf 10671579287) (lf 3457393) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 1744981) (lf 132507192090855))) (node (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 14228185172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4765294659) (lf 1745053)) (node (node (lf 29139004497941) (lf 3375401) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 136349643374616) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 15504007331)) (node (node (lf 50029725442067) (lf 3178833) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916265447603) (lf 123159530176596) (lf 103916265447603) (lf 103916265447603)) (lf 5302214727) (lf 9150666052579047833768)) (node (node (lf 87045020344130017658339344) (lf 3277179) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399665309) (lf 1540282755446259734) (lf 8855513644349823500462))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 1333091880732491784) (lf 16644104312) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 46734412128323) (lf 69825364418591)) (node (node (lf 7822230220957885309060) (lf 3473717) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 119310502125705) (lf 1062977070778040516)) (node (node (lf 981886983818403986) (lf 3359067) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 20804059158) (lf 125358956118106) (lf 20804059158) (lf 20804059158)) (lf 1712209) (lf 62129722662989)) (node (node (lf 2885984291) (lf 10200743941) (lf 2885984291) (lf 2885984291)) (lf 69823350956091) (lf 123709622509781) (lf 132507192074449)))) (node (node (node (node (lf 1597603) (lf 16712007864) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (lf 1144019871287689390) (lf 8265118743802991411352)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 14630920282) (lf 1400875) (lf 1400875)) (lf 8412670172896167501956) (lf 9371954918371161194702)) (node (node (lf 13745439023113) (lf 3440961) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446957) (lf 126456320278586) (lf 62126769446957) (lf 62126769446957)) (lf 120410416439491) (lf 8781695141208057757862)) (node (node (lf 2214846487) (lf 3457383) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455803985946) (lf 139653412798566) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906966672) (lf 8855504637150434525356))) (node (node (node (lf 1122439) (lf 1720444884026638398) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 10201653272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421857) (lf 1843419)) (node (node (lf 14161191059) (lf 3244321) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 98966247473176) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007083520195) (lf 15101321377)) (node (node (lf 101715631349909) (lf 3342663) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170915) (lf 116561655005256) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 132506789388457)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 186922681532436) (lf 140203907735783))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 14630838362) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 53332690034767)) (node (node (lf 83417800140907063963435012) (lf 3506473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 105564391079976) (lf 12685025453) (lf 12685025453)) (lf 44535120437257) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517816152213) (lf 131955623329876) (lf 99517816152213) (lf 99517816152213)) (lf 7449862223) (lf 131407546245291)) (node (node (lf 106113677910169) (lf 3359103) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 122610110882003) (lf 1974385))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 10201735192) (lf 128104984289447) (lf 128104984289447)) (lf 55530505183301) (lf 123710025195735)) (node (node (lf 47830836387863) (lf 3408183) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184565) (lf 136354072559706) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192783) (lf 132507057873125)) (node (node (lf 12013838499) (lf 12080021509) (lf 12013838499) (lf 12013838499)) (lf 69823350956079) (lf 123709622509769) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 548883) (lf 1859763) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 12885991488) (lf 15235113123) (lf 15235113123)) (lf 8523341871) (lf 136903762043033)) (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 12482723857) (lf 128104984289445) (lf 128104984289445)) (lf 112713432342723) (lf 140202833862871)) (node (node (lf 5838725143) (lf 3359035) (lf 5838725143) (lf 5838725143)) (node (lf 16040452267) (lf 15704948788) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 196819494158374)) (node (node (lf 10537361557) (lf 3514795) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184553) (lf 131956428636256) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 130307900350669))) (node (node (node (lf 303109) (lf 1040475) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 1917061) (lf 125905424130211) (lf 125905424130211)) (lf 35738356260913) (lf 1558297154224209946)) (node (node (lf 1319057) (lf 3473689) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 56630151028807) (lf 9371950412022486253726)) (node (node (lf 1261025489527685128) (lf 3391811) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 132503030849705) (lf 109964048269376) (lf 132503030849705) (lf 132503030849705)) (lf 1053955576194228418) (lf 136904835916005)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 139654083887216) (lf 105015911276699) (lf 105015911276699)) (lf 14295916691) (lf 69826572574799))) (node (node (node (lf 40134926082057) (lf 140203706269886) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 12482723847) (lf 3154452519) (lf 3154452519)) (lf 7121298999747529801888) (lf 1794205)) (node (node (lf 14161240211) (lf 3178789) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 1013431976446263456)) (node (node (lf 7969714099905612644488) (lf 3490121) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 136905372803241)) (node (node (lf 35736342749209) (lf 3473785) (lf 35736342749209) (lf 35736342749209)) (lf 11658630518499585654812) (lf 14564368581) (lf 140203773485287))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 15435874311) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 53332690001951)) (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142137864) (lf 1603340847750348836)) (node (node (lf 102815008776339) (lf 3539285) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 125358687682646) (lf 828761849185206420) (lf 828761849185206420)) (lf 13893198023) (lf 129207851638955)) (node (node (lf 123708011454617) (lf 3539327) (lf 123708011454617) (lf 123708011454617)) (lf 12685058221) (lf 122609976533143) (lf 1657386792662171728)))) (node (node (node (node (lf 1335429) (lf 3080313) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 14228168788) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405471) (lf 119311307448473)) (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 13422362641) (lf 128105521225897) (lf 128105521225897)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 118208171548823) (lf 3195197) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 105565599039546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486230763086635074) (lf 131407277777095)) (node (node (lf 12684894365) (lf 3424613) (lf 12684894365) (lf 12684894365)) (node (lf 1116998273120764072) (lf 15705342052) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 132505178595529) (lf 16175177957))) (node (node (node (lf 1351813) (lf 1941693) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 16644087928) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 14698569931)) (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 16107044881) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 1585320401457250336)) (node (node (lf 119307280507029) (lf 3195205) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607917) (lf 123158187999296) (lf 132504104607917) (lf 132504104607917)) (lf 5436448837) (lf 132506789404873)) (node (node (lf 10805829783) (lf 3375473) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 14698569923) (lf 13503521126143398363182))) (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 869299194036617376) (lf 1843405)) (node (node (lf 46730922074131) (lf 3211559) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 8486430125394151096454) (lf 15369789603)) (node (node (lf 1269787) (lf 3293515) (lf 1269787) (lf 1269787)) (node (lf 169328347742228) (lf 139651399532616) (lf 169328347742228) (lf 169328347742228)) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 53328528777241) (lf 3187075) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 1761367) (lf 140203773485231))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (node (lf 1333091880732508196) (lf 16107044871) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1613893) (lf 69825364451415)) (node (node (lf 6641530511650192507012) (lf 3375413) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 131952670539816) (lf 4228259887) (lf 4228259887)) (lf 119311039013063) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 170428463366166) (lf 136353804124246) (lf 170428463366166) (lf 170428463366166)) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 8265006124671490523280) (lf 1187845) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4362592315) (lf 972895731106496662) (lf 1657386792527724592)))) (node (node (node (node (lf 1597575) (lf 3080313) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 14630821978) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 136904298930329)) (node (node (lf 1695919) (lf 3326229) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 14362001425) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7822338331541218279556) (lf 140202699612319)) (node (node (lf 963857191810515078) (lf 3350935) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62126769446959) (lf 119859250413626) (lf 62126769446959) (lf 62126769446959)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 1548445) (lf 3359079) (lf 1548445) (lf 1548445)) (node (lf 1531963) (lf 15705358438) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 16175177901))) (node (node (node (lf 188423) (lf 8523735103) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 1105937) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187618913386528) (lf 122610245001371)) (node (node (lf 10134659219) (lf 3391773) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 17046683665) (lf 129205167022243) (lf 129205167022243)) (lf 98531217821735768159698950) (lf 193520556703776)) (node (node (lf 119307280507017) (lf 3211591) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855301943827497320592) (lf 131954281152576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027432139) (lf 128108608430249)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 22817710148) (lf 140203907735787))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 14362001415) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 1008926177527169180)) (node (node (lf 46731190542357) (lf 3408169) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 15772442819)) (node (node (lf 50031738724379) (lf 3211601) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740197) (lf 125358553464916) (lf 101716973740197) (lf 101716973740197)) (lf 6375989323) (lf 9150666052578913616040)) (node (node (lf 87046200935750735069642768) (lf 3309947) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12685107381) (lf 188022797295638) (lf 9372026984762365821102))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 17046683655) (lf 97318121824421) (lf 97318121824421)) (lf 55530505150531) (lf 105784551419033653416149022)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (lf 128106595147913) (lf 1062977070778040484)) (node (node (lf 1286173) (lf 3391835) (lf 1286173) (lf 1286173)) (node (lf 170428463366166) (lf 126458467762266) (lf 170428463366166) (lf 170428463366166)) (lf 53331750412365) (lf 62129722662957)) (node (node (lf 1306066984232058915) (lf 10201636888) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 4362592303) (lf 119311441764553) (lf 132507057856689)))) (node (node (node (node (lf 873787397950718084) (lf 16711876792) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019871287689374) (lf 9150593986187843240088)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 25841543503907) (lf 15033171985) (lf 25841543503907) (lf 25841543503907)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 18143619768329) (lf 3473729) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446953) (lf 15704997946) (lf 62126769446953) (lf 62126769446953)) (lf 129206509461699) (lf 1044962122311188646)) (node (node (lf 4228128799) (lf 3506535) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559987) (lf 16108044400) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609772716176) (lf 1957999))) (node (node (node (lf 1237127) (lf 140203773386943) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 11274616839) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691389105) (lf 14698586317)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 102264782405656) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 123710025179297)) (node (node (lf 119307817394325) (lf 3375433) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170899) (lf 117661166649416) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 136904835899593)) (node (node (lf 14966841503) (lf 3375481) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 14564368595) (lf 132507192058063))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 15033171975) (lf 783718705347707014) (lf 783718705347707014)) (lf 14161584323) (lf 69825498701915)) (node (node (lf 83418980732527781374738436) (lf 3522857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 1477224663142154308) (lf 59930162274341)) (node (node (lf 10404369013426501156891) (lf 3391829) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916265447573) (lf 136353669906516) (lf 103916265447573) (lf 103916265447573)) (lf 14027448523) (lf 130307900334251)) (node (node (lf 123705863954585) (lf 3383707) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 119311441748167) (lf 62129856946257))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 11274616849) (lf 101716168335497) (lf 101716168335497)) (lf 55531042054213) (lf 123710025195727)) (node (node (lf 5838675991) (lf 3424567) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (node (lf 101716973658265) (lf 139652607492186) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 16175177963)) (node (node (lf 15235063971) (lf 12080685108) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 136904298930391) (lf 1085498367919390896))))) (node (node (node (node (node (lf 548899) (lf 1728691) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 13422362629) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341855) (lf 136904298930389)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 101716168319113) (lf 12483436602) (lf 101716168319113) (lf 101716168319113)) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 84023517438318590189256710) (lf 3391803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3539297) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184537) (lf 136354475212896) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 130307900350637))) (node (node (node (lf 565253) (lf 1040443) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 16107044869) (lf 99517413499043) (lf 99517413499043)) (lf 35738356260897) (lf 14967070931)) (node (node (lf 1450129) (lf 3490073) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 15436226662) (lf 129204361732267) (lf 129204361732267)) (lf 56630687899719) (lf 1843297)) (node (node (lf 1261025489527668744) (lf 3424579) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 132504104607919) (lf 116561118134336) (lf 132504104607919) (lf 132504104607919)) (lf 1053962173398221003) (lf 128108608659657)) (node (node (lf 6375596055) (lf 3211631) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (lf 14698602707) (lf 69826572574767))) (node (node (node (lf 79790579942186610048679940) (lf 140203706269886) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 869299194305118384) (lf 15101239501)) (node (node (lf 7748434236364146507923) (lf 3195173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 127008023044291) (lf 15504023779)) (node (node (lf 7969822186296669536392) (lf 3539273) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661720085) (lf 15705112648) (lf 33538661720085) (lf 33538661720085)) (lf 1941709) (lf 132506789159081)) (node (node (lf 53328528793625) (lf 3506553) (lf 53328528793625) (lf 53328528793625)) (lf 11658617006051033448476) (lf 14564368533) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 15436144742) (lf 26940786663461) (lf 26940786663461)) (lf 14161633475) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3211569) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 119310502125765) (lf 130307766132963)) (node (node (lf 120407194820755) (lf 3359063) (lf 120407194820755) (lf 120407194820755)) (node (lf 846776247694688404) (lf 126458199326806) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 7084274890716363292816) (lf 1105925) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12685058205) (lf 999917878962176198) (lf 1657386792662171696)))) (node (node (node (node (lf 1597573) (lf 3080313) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 14362001413) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117051) (lf 136903762026649)) (node (node (lf 1695879) (lf 3195157) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 13422960712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 140202699612375)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 1486237360290627659) (lf 131407277777063)) (node (node (lf 1319069) (lf 3457381) (lf 1319069) (lf 1319069)) (node (lf 1116998273120764056) (lf 131956697071716) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 132506252353743) (lf 132507057823949))) (node (node (node (lf 1613957) (lf 1933500) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 17046683653) (lf 125905692598437) (lf 125905692598437)) (lf 1441187619047702576) (lf 14698569883)) (node (node (lf 1812111379) (lf 3244315) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 16107315312) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 193520556818464)) (node (node (lf 101715631349911) (lf 3227973) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 125357211287616) (lf 132504104607913) (lf 132504104607913)) (lf 7315529805) (lf 132506789404841)) (node (node (lf 12819112095) (lf 3408241) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 14698569875) (lf 13503584177088541343790))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912532515) (lf 13422878792) (lf 6912532515) (lf 6912532515)) (lf 869298094524989600) (lf 1843357)) (node (node (lf 46731190509587) (lf 3227943) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 15704719384) (lf 7315365933) (lf 7315365933)) (lf 8486466157489772093574) (lf 15772475619)) (node (node (lf 32437673631771) (lf 3342667) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387141674136010772) (lf 117661971955796) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6376005711) (lf 8855486620552901755048)) (node (node (lf 53330676293661) (lf 3195259) (lf 53330676293661) (lf 53330676293661)) (lf 12953559227) (lf 52232641372183) (lf 140203773452495))) (node (node (node (lf 1679493) (lf 3260681) (lf 1679493) (lf 1679493)) (node (lf 1333088032240467976) (lf 16107233392) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 7822122132367603810436) (lf 3391797) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (lf 128107132035271) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 20804255782) (lf 139652339056726) (lf 20804255782) (lf 20804255782)) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 35738356244527) (lf 999917878962077846) (lf 132507192107241)))) (node (node (node (node (lf 1335443) (lf 136904835801273) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 15033171973) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 14362484822) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412634141899923931268) (lf 140202699579599)) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 123157785346106) (lf 35737416605737) (lf 35737416605737)) (lf 129206375243971) (lf 1071984270166999238)) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (node (lf 4228358203) (lf 131956831289446) (lf 4228358203) (lf 4228358203)) (lf 8265082710607389065360) (lf 15906676941))) (node (node (node (lf 319495) (lf 8523604031) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 1187975) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421881) (lf 999919527894007962)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 17046839422) (lf 837765199746654370) (lf 837765199746654370)) (lf 113812943986883) (lf 15101321433)) (node (node (lf 119309428007063) (lf 3227975) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497287824) (lf 136352327729216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 14966579355) (lf 3506545) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 22817710100) (lf 132507192090831))) (node (node (node (lf 368657) (lf 3293443) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 14362402902) (lf 127004935774371) (lf 127004935774371)) (lf 1450199766641705027) (lf 1826911)) (node (node (lf 46732801155093) (lf 3424553) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (lf 40136939708425) (lf 15772442787)) (node (node (lf 50031738707987) (lf 3260753) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973740181) (lf 126458065109076) (lf 101716973740181) (lf 101716973740181)) (lf 6375989319) (lf 131407546245347)) (node (node (lf 87046201075363972919820304) (lf 3342715) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12685107373) (lf 188022327394326) (lf 9372026984762097385646))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 17046757502) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 105785658228184424664121374)) (node (node (lf 1677910035) (lf 3522869) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 119311039013061) (lf 1044961022799544484)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (node (lf 106115288703145) (lf 15705260122) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 1639371844329504812)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 4362592287) (lf 136903762043093) (lf 1085498367919587536)))) (node (node (node (node (lf 1089541) (lf 136904768684216) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 15435874309) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1144019871287591070) (lf 9150593986187843141784)) (node (node (lf 401425) (lf 3375385) (lf 401425) (lf 401425)) (node (lf 1342097980676988962) (lf 15033573472) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 47833655337027) (lf 9371954918371161194654)) (node (node (lf 18143619751945) (lf 3506497) (lf 18143619751945) (lf 18143619751945)) (node (lf 91880723694654925561987088) (lf 131953878499386) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 3539303) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559979) (lf 16644915320) (lf 105016045559979) (lf 105016045559979)) (lf 14430150867) (lf 69826572574823))) (node (node (node (lf 1368199) (lf 17114710238) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 106115691389089) (lf 1794261)) (node (node (lf 12013723795) (lf 3359011) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 15101272273)) (node (node (lf 119307280490633) (lf 3408201) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (lf 1712333) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 3408249) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 14295916741) (lf 132507192058031))) (node (node (node (lf 630813) (lf 3449251) (lf 630813) (lf 630813)) (node (lf 1035920284480454790) (lf 15033491552) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15235326147) (lf 53332690034719)) (node (node (lf 99516071190675) (lf 3162411) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 12101424440460528091144) (lf 195720318328900)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 139652204838996) (lf 103915996881045) (lf 103915996881045)) (lf 14027448519) (lf 131407411962059)) (node (node (lf 123708011454623) (lf 3441023) (lf 123708011454623) (lf 123708011454623)) (lf 12953559221) (lf 122610110881991) (lf 62129856946225))) (node (node (node (lf 385055) (lf 3211535) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 11275477032) (lf 128105521160359) (lf 128105521160359)) (lf 55531042086981) (lf 140202833862875)) (node (node (lf 2080563219) (lf 3473719) (lf 2080563219) (lf 2080563219)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 4093878293) (lf 3440993) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280873) (lf 125359358771296) (lf 136901614280873) (lf 136901614280873)) (lf 62127843418185) (lf 132507057873101)) (node (node (lf 11476983971) (lf 12482723845) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 123709622509721) (lf 1085498367650955440))))))
set_option maxRecDepth 524288 in
private def p2173072 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec5178825142532864de8c9f93ba276a64ec7011937314c4de4c99804e009464bc6e3184f309c4094c958fd6324e4e08c91938626c2647c68f0be1323625287009917250c4da89c4919f26ec4674c8998f2206a643c867120932164338c83937a204a640c02500460d3263fc4c118bd31c663888d898fb12442834c7b98ea236a63cc37b069a27ea63bc725103131d6431894498e7250c638c861138a204a637c783105d31b625785d10ab61c02635c96b1386277a634c37b1035319e260871c98cb2204631c9bb126d318633584af0ba1317e2cf85f50bd930964098c2511dd31761ef844e98b70f7c4174c5989821cc4300871d100617b262bc249069a1c1462ac8ed18a727744ca4c518a8601da627c47d0dc5313630a881c9897167c2fb85ea989304641b84c478dee1bd42a28494987f15b461f4c458fa215b404b4c43856a1dba620c2570e661c7261fc30b012d30f6369801c909f213c5c14c3b855e0eca61cc31d0492086461bc70304da30d64ca8c3393ba234a618c2a5075d30be20b8415012d30b62da849d08da11aa615c6cd101130a63e0883e984f262c612c9d9137d308e0828103177530861b78703183f23fc60ec9b51335302e43e8082980303242db4bf784121be25f9c4170d32211a5f1c0c90699213e5f1884f0ec60acc1568a9f14be286429c80770c8a2dc44128b89108220fc20b8567012d213e5f182b3056a0ab454f8a5f1432213c5fb8803100e2ec45f28b71104a2e2460087670ee22f1c3c18b7f18160eb420b8097183a007405d85a516a62fcc5a08c1388fa1b7c4c7886112c230625f9c3eb104a2e243b88b530a922dfc5b1883f0cae15ac6098b8717e6204c23b89c50dbe305e430898e98272dfc50c8c13182e1d243708ae5046e08641b38afe983b15241f58b63100e200c22885a308c62d4c41f81930cae2fcc6098c170dbe1b8423e820916820d9c3a48aff04322b9260bc989131e219c43088f912c2306460b8b40983703f41b84c1988fa16d260bc7310e922e045728c1584920dba609c71710322e04609898910ce23e44b383710ba203f42538ac90c2e2d02609c6df0dc211f41048b4106ce185c57f8c119592303e07e80d70baa16dc601cc0312cd2fce5b18a9d14ba285c5c38813137a26fc433885d11f2262c1b8836f0dc2040c082823f03e20024390884d17e62e02605ca9f143206245e3884f105d30065f1884f18192fde4278be3055a2fdc5b888251712302c6008c0d8eb620ba605c75d105d300642083a310112fde54f8a1917d7190c3228076909f2fac5c48be3073e0e841da82b5055a2a7c50c83d907aa2fec03b884f17ed2fe642e88ef06952fde404876110812ee63678808909f14a457f8a9f14be28644018bb10ece2d8c3ce8be10f8a065c5c088430ca2150c32b8b53109e2e1c4088bb9137e034442e895d0b6d213e57f8a1914ba285c6008b7f180e2d045fb88ed11ea219c431899517f2258c38184ad049e09444278009181303442db4c07894e11f4602cbf90b6a300e433895a98031be4379873f04692fde1a4834b0412035c37c8ac916fe185c10c881d07122b92427ca9d14ba2124426884b109e21c443f8083095e2fdc1a48bff91da2ff64338bf992ce17425fbca9d142e082437c8b7f04361c04031899501b2219c476834a97732d8c54e8a5d142e20444de89bf10ce21744b3899511de17443818349095e12b40f88bb897e7213c1288bb497a3002410d8bd097d72f8c1568a9f143220945b883d917e52f962d785ad00392f8e54f8a1917c62fac40283b117ca2e244128b7107b20f5c5f9c64300ed2f965f28be317d620141d883b3153e297c50c841717c22fec3b54be597c62fac40283b107662a7c52f8a1917ca2e2420b8415012e144c5fb4beb97c62a7c52f8a1917e62e245fc8be10ede2ff41d883af067e0d045f5801c97fb297c54f8bf317122fe45f0876914322fea5fccbf317122f8c54f8a5f1432105c1d783b3067e0d0400e8bf90eda2fee1ec8bc697f32a7c50c851717ef0f641eb807697e72f8c54f8a5f143220945b88bf30a422f941d88bf5867e0d0400e4be587b22f925f9c76d17e319145e34be98ed21dbc171853b00ed2f8e5f18187153e28645e38be897c72a7c50c8be302c22fbe5e3882e97c7286452f8be3067e0e9400e8bef16e22fb441281b710862e225f7ca9f1432058c5e38bd697c7286452f8bd5153e0eac0da8be30ed21dbc29d8beb003a2fb40b1851f00ee025c1708307040d2fb60c4816e97d72a7c52f85210a3a2dc404b8825082a2e225f1c1b5153e297c50c830b012e1f2c2b48b8917c620945b88163178d2fa65f18a9f1432061c1eb853900ed2f9e11f8209040d2f9654f8a19104a2dc41eb851900ed2f8e54f8a5f14321db43b586d50dae00740b5816516e220945c48be18f9a1f2c04b4bdf90fe2f760318bdb909e21ca5ecc84900112f5e36a85210ed92f5636a86d700392f4e0048bd180c621244e68870979f0dbc4de8bcd93ba23e25e5c87d139a254a5e4c9950e012f1e3c5878900ed2f1619c83c907592f0e26085e6978311f45a04bbf896e2ef628d846a9777093c5dcc251176f0024041884d13a221fa5dac87f01052ece22f845b0ecd2ec62d485ab00392ebe12b871c975b03942e54bab84560cf41ad801d091a172a5d4c22306c9) (ReplayFast.packedGroup 6 0x2f7c0414e1981fa175a70bc2cb058a10d270ac0fd06e5382623686fd1c122a3c23e8a930bee181c54b8a9f1c27129c2c187e5135a2f264ee8bc89c1302a405380a30112021c51b86010e920a4c70485009c2307241fb84329c1f035c2dc4e0d83a21aca705c3b708613826131801b09a1381e1db83489c0b1cd438b4e0390e2018a700c219189d37fe207844a9bfb185c53d8dfb81ae16da6fcc47d0dbd37de65886de97b3212c5ec4df5894e17426f9c80d1be3035c4e38def996a16da6f6c0d7069537ae36f8de9995e16d2675c5a719d5379e40484670c5a37526f2cca50dc125264e689489bc7116c29b84989bc3377c3288cb89bbf20bc3298d1a9bbb02fc0884cb987c632e26edc5410a7a1bca6ecc7bf04b61c626ebc64d19ce20bc3278cb89bab14e42914dd3907e210c2098c3e9b2b13246ca4dd18a8e373e32780769b9b150c24a4dcb9b962d042fe8b3c9b9718043088b629b93150c24c4dc78f7e1ffa6e2c0a501522a5c54f85fd0d89370e01e80410be2295a6e0cdb91b7f1e645f54dbd8d8e1bda6ddcdb90f2a2faa6dcc82f07c22faa6dbc045024d36d62d386370be202f4322816c9b6706b40dc844a9b631f042c687fe9b5f0e0c0f281489b5b0f7c1b14dab897e1c5a6b5cd6b11dd33562fc8cd49b53063c68d4da7865e111a6d2c309052d368e19482989b4321744be86ae9b3f088c6cec2550529366e6c78a0a9b33341c4064d97936a250a6cac7bd0e2d364e19c8bb89b2308fc3904d8f997a33626c6c6590d5d362e11f836e9b130bbc2194d87995226fa6c2c2df00ed360e11f871899f72fc44174cef90c6264250bca2b114a27cc012802319de285c6c089fb069a23bc42e881d11aa0e1c1c48a0319f627da6c0c381103933be0138025004635fc4fd834d11ea218c40c896319dd35fe1c0881a99df183c6774d238d9e1c5a50bc0270042183c30b86151416281c50b8d2319b135f639e8d369a4725744b0885d10c224fc4c78d2309c935ee3da883e99f700940108cfa9ad7276446a4d239ad6348a6bcc9dd131131ae63585d09aef270c4b54d75980617426b9c9dd12cd33ee67d826e9ae30b7c1b24d6f863a09ca6b6cc53131135ae39b8d36914b03f44524913910626a4489490d93a22432674c4a70e01328e2d0880899331b2440448a581ea22945158811141e328c5018027004a008c4df885d11de25741a685b913f6282c64c8ce91435328e4088027004600844df89c710ba218c4ae88a70b72049c50581d11946285a6b4c025004632da664c3771991359e5d888089ab7009c0108d5a9acb0ce41e483609ac70dac219488792f2216e041885b110d229607e88a49ac310cc6a2c7e10d6534862c186b299cb26544ee893c991320143b448a581ea22945074c7982d618da452c8a5142e17f46728a2f104a284c46cc5a71a4122960138023004222942fb86011416281c2dc895d10ba228409381d11912280a452c0230042229409381d1140631e447988f510c2218c46c89631a89229601380231142229442e886112ba23646774d5f8cae1aba69bcd4f1435340e69b85ba9a03257467cc9d912f9322666c895d12c6217443188f5191224fc46a8027004a0084680826f09ca27dc2c18cf899cb27b44f386850bde2064421883f187e1c340d784ee91b320642cf85ed093a009c01088d9128613845038d0319c9357622c84cc9ab7160c2724d598b06195c3594d5782d60eca6aac78f00ed237643288dc9aa71dec3fd48d79386235a6a8c6671075353e01380250dc5353624886f29a971e4c4004d1b8f26346a6a4c79f0e01351e25387049a8b33645054d438f3e1c0a6a0c6971a7f1f3c41f4d3d89821c5a69dcc9f12f533064208cc1108534e618380969a6f257c69ac6b51a67217c4bf4d318e562062697c49d0e0134b669289189a57218c4e388109a53007407280c69217242c1e24ce5804a00843a48ce49a4f0dec40e4d2593b223ba674c3df19d1322601280231911340601380211a021394691c583144d348633d85ea98f300940118c791039340e3008d029a3f24fc68ec9d91315346e3ca80769a330dbc68bcbcd11a534564e38d13930a229a688cc5312f5343e682880e9a1b1d0c40c4d0b91f234264ee89169a07206411f8c591a05341e42f89c0915727344554d059382270c48d4d018e561d146808a1e9a07287c3a48d01849227da67fc749194d33f619c83ac915b27444564cfb804a00841248273143e0c743958a2699f31d145134cf7865e113267ac3d5075933ce4e28cf1983a1c0a677c5b9141533b643088d899d71a3428f863699d327b400f882f0ca2194c673c79900ed339613789f699c71ccc670c3851035337e3dd884099bb17f440c4cdb8bee2072277c5fd0d0a1b142f585ef0b52157c40c84ef0999336601380230b71333647c88671999335e2fb8cd58b3e17b2669cbcd11d933462cf85f30d0a17aa667cc7104dd3336469826e99970dbc642cc8511f13326197844e998f1e7438c4cc5984a0d2247bc86511ed330e1c2832f052d330634c87c3012d32fe2dc8cbd92ba32ee42e89bf102132e61f08076994332844084cb7902626fc4ec88ef069932d64318962996712742f64cb18b7232be4c789b512c132b64b1898511e932ae49f8ca993b22572653c37f103d329660b88f29947167c2f985eb0d0a)) (q (ReplayFast.packedGroup 6 0x2042429c1171566201432b80a5014628dc4f88811185a2fd400e8853017e02e40a14c2d937a26fc433885d12ce257461685d090a72acc32b808700ce2a1c15b8811137a214c433899515561dbc3ce87c5154e3aae1278702920b3a846ba861d022e2a4c5598619010a022434e8623152e2a7c32b80a5014628dc03289f1002e07bc19f833b01e22a1c08a81431022214e5418a3313da02a40518099137a26fc4e0886710ba217c47c890512ce257448d897f0baa17442da85b7015a041424e845308da03640048501109221444258853116e22bc470815b1d56108c0e986ae9d572a0c545838d07da0edc3a3873506de10bc1cd8aaf154e094418d829e9d4f2a4c54b8a9f014a028c0428a3700ca27c44318eab002e0cec0788a83022a050c53d8ea70c353aae40d8805152e28dc4f88eb115462aac75987c5154e301c54784f10c2e13e42358a7b1d560072759c805010e019c420876f07460ada758ca970e4a1cf439b8aa7151e2abc757c4a70b061744746c96710ce25ec3554863900a2a4c54b8a9f010e28dc40b8e8d070e185c6bf838915162a3c53f8ead1d5e09747588aa30dee1bd43c6846d0ee22abc2da831d12c638f443189b69d63301c23e8aa70b6a1c744ad849d17f93abe5478805152e2a4c0448a3713e2006c10084cb188e1c745518c07154d3ab603389f103f608d2746ca93152e29ec30d8ea715060ce41bd8e8c9d570cf45418ea79cde37f2751c96f1cd326144804e5d8d4a202404280891d421a743158d750cae39a47558e5d1ccb1b245554e5d954e2a4c54b8d750cae029c0528aa3180e2a3c7538e5d15662aac40b8e649cbb195c5498a971d422a9c5518c07151e3a9c6ba80a7014a202c30e8aab1cba1d341c18e65889a113c41e840f105a399236cc01700321b62734c80915163a8c5598e691d572ee45554e6995262a5c54f8089146e27c45538e690d961b34268801d1d562a3c30d84a70ba2259c4b6886710c2256c4cd85b70192031c09b881b0e7e1c141248a7e9d5702a405186170e7a29ec28081d108da16d46d0cda112b939a65538a93152e2a8c6038a8f0c2e3a9c53d88170e921d0c0e88a7f155e0c74357897d13062174431895d123e16dc21a83b51cd13a9e05480a31d4e3aa6232845f0a013a9e05480a3011228dc03489f109a212642804ea59cba2aaa751ca93152e204451b89f1137a26fc433885d12ce25742ea85b701ea03240638bd5155530f651b89f10da230f2750c6b71ae939d673c8a7a9aeb2a4c54b8d75156639d432b8ea114f639b673688109d43029405181451d2f032473b4e7183a220443578d339a6627026bac81d1cea2a5c5498657014a028c74b8a831ce229ec0a28389019229fc40c8a93152e35d455182191bdf0d346f788f49aeb1cf43928a8f154e129c6ba85b69ce33a5c7384e9f893a02a405184a7151e1cf427f8aa308da3a7610c86e29d2f0e041bf837b14f629fc54580fd0baa259c4b6886710c2234c4ad899b10323a5c54780451d3630645514e9b8e4a1cdc5538aaf04923a6618e82709d2f02a40518731154e09242da870508da127427f4e9581fa0744749c5d512ce219c4bd86ae9d232a2c747c1d10d5d39d632b8085146e39d4559811301ea2a5c05280a3010a28dc08a8017016a02f405f814b07120e1c53f8a8b1d122404431896f0ba93a26043806706e60dc412483eb07f20fb45538ab7150e21041d987c5057139d607a8a97197734ac2ea46a5952e021451b806900ca189c32a86b71cf61a9473a8cba9ce735cc4de4cbb952602940518e8914f605140648e730b6e36044ae8cbb15653a264038657014e0294744844b075a3a365458e8b150d39b673689bc9d1739e44b780fd07da218c48083709d13195c1f58e879cf23a164b788631202306a741c2090ee21e0c3708aa29d03195c73c4e77997a16da734c0c901ae0d8c54146a58c4e01a403286550d6e021404486a51cd2201c4018a930cae20b473b8a7b0112379c1da808700ce39fc54183d5056e1db45554e7f81ae39f62db8cad995a0d2a73dc08500ca03140b74e7981fa175273bca93014a028c0428a371cf239cc73b4d2b9a5625ba73cca97014a028c0428a371cee029405180c90b6e0d744ad81491cd7219c07a8e6a9cef051473ac0c1022939ce03289f1017603c2738cc0f150539be4ad8e6d81fa219c735c9670ba9394607e80d70baa39441a54e698036005c313806900ca195434285b09ccb022404380671cca398a733c089010e019c420883f105e398c1cf8e65856e080c1028de70ecd398e04480690ed61da431484690a45398640e8437010e021472fc3d50831397605480a70f6a1df43fe4e5b8b6a11f45478dfd150639661bf837b14fe2a2c72bc31d0fcd39561da83489ca71e743804e519ae623b2727c49d0a0139363ce883e9c970dfc40d4e498cc62ada723c1a70d65309e61386e09c8b07446904e438a4a18da432c8651241390607e8a7a9c7f160c3f24e3d8b061fb271dc3eb0806112c1e78a869c731e743814e3788f61b7a71ac471093e1382719c0fd1c630fb41b84e2f84921c12716c33b067a0072715c47f0dbd38a603289f106c20da419e80ee9c4f1cac40d4e2591f2277444f4c919922228a711c6010bee2a3c23e8a929c43072c06981209c3f0024466884d93a2213270ec1cf1c37) (ReplayFast.packedGroup 6 0x2acc6998a8f02e230ac53d8e711516113c22683b507be0fac5418811137a26fc4e0886710ba217c47c88ef12fe1abc624834a98571a942fa80a9014a028c0a4814b0bca302e2e484fe82e31a9432b8685153e3a945578c33156634cc54781710d0a2a7c7528aaf0d4a30cc55986570152028c2fa85070a0a11b4248849d09822a8c553880f137a26fc4e0886710ba217c4ca898b12fe1c045efc6df0fba1aaa0b8c685153e3a9455786a518662acc32b880f1382217c4bf8eb7151e17d432b8685153e3a9455786a518662acc40789c110be25fc75b8a8f137e21744c588ef137a219c4ca859f1cce29ec7388a8b0d561abc2bd8581039a071c605849d0bca13a426085cb01922f7c3a0839107be05c41ab8c2a97bf2a9c51989ed01322a8c3a683770e0a2a0c128834d0106086c5ef4c0b8b3e28cc4f680a9014602640428a3718be13fc6ee846d09222a8c36f8aab0eea1f745dc8063154e21c4381884b909609446054e678cae1a1454f8ea5155e1a94034868f18662acc40789c110be25fc75b8a8f137a219c47c859f0152029c05280a3011228dc4f88e6718be13fc07a810b090e00742918aab0dae20245fa820306e22a1c3b683eb07da20b42258a8a9ccf2acc40789bf10ba23bc4de8867132a23e434780a7014a028c0448a3700d227c424e85e5097213040a28523154e032407480e1150600741a583b51cce1d0453f8ed70492112c74dc3eb06dd399e553874d07061c04545879d076e2aac5438c438dae310a619c59f011228dc03289f10bee207440c8c3314fe0e243a4873f06fe1ccc73385ed1aba13342e5801901d9399e0428a3700d227c40888019016a398e24b85ca986717dc40c881d155e1a1454f859f0cae01944f88eb3154e30cc551873d1d362a3c2c18e6315160e1c53d8249008a399c433893d1dd5399e7718aa6996703d46594e638e7a3ba2619caa704ca206440e8aaf0db61d3c7338e631506086477888411af230cc5454d79886e20bc12487711dc635e474e4ef195062a9c55780a7014a20f46198a8b1caa112a619c31d049209b46198ee29cc71b6c40e8aaf1b02349c53d8a8b03a2092418e8e6310821e74381899510ce245c4d684351cb23bbe1da8e838ee220ba731cd271516021c0428a3700d2019c4f883eb1cc21064219882f067224643cd880910ba2f544c58e831cc5399e47688ef10ce21744ca89191cce2a0c6c08d2714f62a2c0e88ebb063a3b842194eed87d62102733c8f310c2263c4768867132a02a405182191d3a1b8c3b8846d155613fc7338e53893a394a759c5f7103220745578685153e167c32b806513e23b0c3928a8f1546160c7748a8b1a4e0e1c5418a7b0432011475988ef10ba24fc775c4e509c611b424e85cb0bda02d40764eb3814e0294034806713e20d241a683b5019220bc22585cb0f3620f424b845b1772006c7594ed381923b4a774ca8f0b060c7477289b310c226043554ee787d63b743f34ee58fda1fac3b8879d1cce2aaa771c8f9132a0dbc3818ee187d63b763ce88409d371cfc53f873d151e36046938a7b1516074402286af1d36235c4bf4c2b946e27c44048c2b0d961bac00e8e6381ca0d9a694c39306c905c675286a50b3e021c51b806713e205c4364880906720cf419d8edd003a0adc22d84611cc61bcc37c8c5f0f8a08c43a941718d1e167c044808500d201942938edd1a5205c476fc3d5105d3b762cf8a3713e2201419e833b003a123437c846b0bbe2eaa694ca3713e2202461586cb1a513b5e1c680e907253b4e23685ca9d6b1b644044e9d84321b82632cd7911f11a9603480650d4a3194342868f0ca931963528a930cae2adc75a8a9f18ca2abc5558ed30efa02a405387fd0f3a3b5c5458edb13b6219c4c489bd101a2acc3a187450e6e20bc5478a7f15460f7c23e8e9d15053b6e05380a51c7620ea76bc0a701521df43fe879d1da63b5c76cc86713b63b3a76bc97b131226f44068ab30e861d1439b8a8f14fe2a8c23e86af0dc6074410c8a7b15063b563028d809da71df405480a710013b466508ecf87f220ea764c0a9014e1ffa632c06900ca3ad432a862b0c521a942d38a9f156e1f6c54986570112021c5558c6515663b245478eb712fa21744ae85b508da11f455187830d921bcc3b387250fad3b2655b8827150e2aac5498ec3154e1e7c7644ecd8152028c03489f109fe14142368ebb0e7a2654551849910ce2ecc4c48ecb8ee21b7a764cec3154e180405480a31d9213fc282846d1d763b1e76385b49d9328dc4f8849d0bca12e45fa880917aa031c06485b70e023b1e629895a98cb20346998a8f104e2a1c55585cd146602644de89bf1382219c42e885f132a276c4ae897f0b6a1aac236857b1d8e2a9c3cf883b0e061c04179840708a612c463280829d8f28dc4f886cf098211ac762cbf5101134ce75b8d3310193b0e05480a31d83130439886010a093afe300881e9d230e041bd8e9114f53af606b834c9d771d2453f8eb984921c0a75bc5830d553ad655b86a50cf63ac64128a9a91fb270c47e4ea793be3a864e189989cbb08641a48ca5189d35d63be87d8985b1b3c3b349058efa2aaa352c089010a1a9475086a290a705ec35746a5810a0224750869d0c52188c5498a97153e35d43528657146e27c472e88051d4e2acc30c861d120a214c19e801d185a))) (q (q (ReplayFast.packedGroup 6 0x6c2328e5986862022352c649153e2eac26a81711d622adc41f86a5010e022441f8843103a206478687d3154e2abc3ce83eb13e201a46bc8771105e379c1da84371cc2200c36a8a8b15063d8448d89c311e226641a58ebb0192398a6bccaa7155e206440e8aa31ec61d2453f8f65138626c43f38e59063a2a0c6bc8a8a9ecb266475d4f63955e2a3c3a78583070a0e243f28a8b14f626cc0e889b513021ad26bac0a9014e021c0448ec91aea2002482c0a9014e241271dc0a7014a38ea7b0c431085e074418e8a7b071229fa490c9211246261c3574f5f81ea051453d4f5d8e4a1c627adc79f155d3d0669585d097572eac7a08a9a98fb02a40518c7c9eb31fac7abc9b513653d462c184dc9e8b0ce44044bab89aa05c404380891e8a3c445d58ab31ea63d446f38c770fad3d565fa82b69bcf019c0328089105e207442184371cc20fa41cf839d1bce1db27a8c08701123d427a9c08701121e0c7a8cc770fa52eae7a28f11155e1e7426a817101520294051808700ca02240348bab0ee21e0c36287d3153e19547a98f51151e1c9c2834f5389222a3c7a8c5831e9f1f947a6cd9913613c4604380890d921b1c3e94bab95362eac7884f1788da39ea6c3cd870b692eae26a806900ca029405481710d8a19545d58aa715363d3437987270e1a2a3c6b38f169e9b13540348065014a02a40b886c50caa2eac5538a9b13e228dc248848d0b7e2a3c4048f170bce17ac38680bf0dea07ec00e4f17814a02a43628a9f152e196478b4bab89aa05c405480a500ca01a45d58be38d8a19525d5c0891e8a021c37e87d3155e135454d8171146e192454f8bab151e2f8c6ae85bf0bce2a5c7a5c6591d5d3d1e75985d097c72a3c557880b0de61be43a9820904622a0c4068d33137e19644ec8a9711de167c5f185ca975702a4051806713e228dc24886f30df213fc3a08f47046a3d2c2318bab10113d2e4f88a370112134400e859f1e930cf44044f47811201a400d81f90a461db27a2ca9b15561ed47884f098e7235326e2c78d0152029c39b88009acf167c2f344d5953605c478486a709aa2a5c6e28ab31e823c4475285f3152617ec5478f3f15463c4479d8d669e871b1c11887290ded359e2ff8a7b0be62a4c6b38df31505359e2f98a93010e022440a89bf13b225742da846d1ace3c3436487d29e8305c441f8f109acf27c451b882f0df20d641158d669e7f11f473dccbd0b6913567848a9b02e2135455986070c2a18445498a7b151e39ec551847d0b6a256c4ee8967132a3cf455b866d1cf13cf641f879d1e1a33a45534f3b8f062aaa792c0fd1cf20fe475183709cf72a6c7888f0909aa2acc30a8a7b0c0e2a4c0b8884307d639ec62e8f371505317605380a506f6317273dcf0909aa2acc303817110860fac41f861514f62a4c2e6808700ce02247928a871e6e2a0c19c83d5105e1e343c187d30d8e202473d83b105723ce600b801b0b613cde07e80d70b6e0dc4797cbcd12b53c960b88843010e02141ca841889ab3c240b884d51e5e3c945494f33876a20ba792ca9b0cda2adc337866b102226fc4e289bd13b226d44ee895d133623e44b385b70b6a3ccc7924f358e521bca799cf3307d621143ce8f350b9e0dac3834f35946602644f685d7094e12b4547861314f603345dd83729e670dc4519809913da173c07e8a7b0c262a3c2378c230e093cc61b88c2306dd220644080829e5f19247844f2d894e386264ecc9d1019135654d84d51e213cae295850c9ceb1c8c37944d59e1205c405280a3102226fc4e289bd13b226d44ee895d1366259c2e885d501ea192454985b70b6a03242368e750c26050c547847d094e13545518aa70d8e20fc421879d0d4a2abc3f587e50ee220bc37984370e523cac5454e75937a27744b38e749e570c7453f4f25954e3c76786883e9e132a6c0b8806500d22a7c32a8f090bf218343078a97151e2acc32c8825156e3c5e40989c1138625fc75b8f17155d24163ce89049e132a7c78481711e3a2acc2fb8a970cb23c947884905920a1ff2794c97f1e4f270c4b58e789e4b17dc54b860b151e20fc3ce8f0d154e3c8e2538f218ba225b44da899b0e013c7e3c6882e9e3b209455b8a7b0b7a2a7c0b88f19155e20444e289c1137a3c544da89c313ba2a5c4a1897f11f217d454785f10b06127435a84e31086047478dc3eb06e13c664128ea5156d3c5e352883e9e2b26f44ee89671e27196473c4f099e123c464128ab69e1f1e743fe4f0b9a761aba784c1711e1217dc7858ab29e1b1f145554d3583a234d2785c0f510860fac7814f09952e196407a8085146e044c30685d5151e259c4ee897b1d6e3c1e7528aae9e0b029c05283eb07da11345454f03990a0dc2780c9c71dff1ad44c1c98513053bf62cf8bc29df700640b58e429df313fc5474ef78e0a308c2eb4eeb8c5e05ac77588089deb03d41b84ef3900e14845eb83a90c6d3bc62908aaa9dd702240438a3713e230f45ea87d29dd3086453f4ee3894e1744430c96d10c2266c3824c0b98160512759cd7312f5399e4cd886111fe0dba624c24906e51a963da8aaa82e305c43528089010a18fc324869c9867021451b812b016a0442615c9db10bb27744d6417182e22172433c0e90295217e46e827290bb1a9404480850c7e192435041719d4a2abc3428a9f0d4a195c05380a51866) (ReplayFast.packedGroup 6 0x26365518a930d9e17344f88a37011201a424c898d1506354c54784cb08fa1c5c2da87b30f8a257467c8c329aa702a405185070a02185c6fe849d14f6256c07e89dd12ce175a4c6c9f1146e38b23abcaab18ae354c7118a9f0d9e07ec389808700ce27c451b863f0f062a4c37986f508da16d44ad895d13ba27644b3897d131a1f1455b8c330cc62a3c2e88489093a209c38e8a8703ee2fd43ab498d8d9e1c644c68ec89aa702a405387b31aa5388e31d81fa9b6b270c4af85b49a6b270c4af4c578e622a3c3928aa30e562aac38981fb02e218ec31f8a9f152611f42da895d13b225f47b78c33955e2adc3318eb6931b07dc5f24941938626323abcbe510111c4e0fd8a9718662acc3ab86050b4e25044048a3702e21c4c2f880851bb92506555817103f62a5c2d38c3315661c4c2f8880501ea1d5c3008a8f0c0a29ec31f8a9313e228dc5ea86c90dae02f405a8aa31c4636d46f48c4f0412250454180d706e23cbc2dd4941952e05c46198ab303f6169c38985f101ea1d5c3028a7b0c762a7c1b38365076a0f7c1bf8a8b14fe07442188d0b1d111c4e54b8c3315661d5c3008a3701121c4c2328ec509991c4e0fd8a970b4e05c404389f1146e022440487130c6e3de41d283a917ea3ab42638aab0ede2f5c3be87d68e2705c40fd8a970b4e30cc5598809093a1d5c3008a8f0c0a29ec31d8a9f014e0294043808500ce27c451b808900d2118429284cd17ea1c4c5438aaf0b06315c764882d0f063dbc55184211c46112c26e8a8b1a6a250262bc601146e022423084cd00d214943e28905904e2ada3abcc33156607ec54b85a702e2021c04289f1146e022403485eb0bce2414421883f103a1d5c20c8e6910120e9462b8bf49cd3021c6198ab3120a07ec54b81711086169c2f5881d010a01a40448a37107e1d5c20c85e710321c344028465099a1d0c77587d30ebe18da451c9c3114524164828ab698af118431b490582e207ec54b85a718662acc31f8a930bd6179c24e8c5715160fe407a863b153e207440c89050e263b0c3928aaf151e2a8c2c1847d09ba0dc47348944920b127407a8085146e2a9c7b48111071229fc124837111fe26d44cd8707120a3d6a7b4caa7093a03d451b8089003213343a18aaf06e2307c6a44c57810a28dc044806918ba20745418387070a29ec0888ddd14fe035c4a188090d921b3c5518aa70432315a3abc387086e04446ee882f12861d5c4044f558862342c1b84f159386250277ec5f51df93c1e1f58ef49e0b23f41b84e3b956e07ec31d8a9f0c7e2a4c40889c11386277c4e289b5133626fc4ec895d154e28cc04c89ed1c762414781883b0cd2199c38087030b6e16d422980ad177530ce54b8f05156e07ec2d381711e0e179c2f880f518663c0a481c92312053c1e3b28aaf0e262a9c24e880d138a26d44cd89050e013b2640487670ed214841018f548e2707ec2d38171010e019c4f88a37011201a4263871310122fd47bc86370a4a1df43d9876904060ada389c70b0e263b22782c7651e0d250e00c80bd1c851d960fd863f15563c140fd8943101a27144da899b100a169c0b88087010a27c451b8bd51e2a108420f816b079e18dc3b283b09e2b1b3c55381fb0b4e05c478a85f1093a3da278ac9f1146e2f540fd8171017a18dc3af883e9e0b07ec4a185a702e23c147568ab69e0b20144f88a37104e2a1c5558bd502d618dc778c76507653b163678aaa9b6b20140fd808700ce27c451b83eb1b6a2adc20183f9150e2a2c1e783ad075605ac1028bd5057136d61f58eac98670fac05380a508060fe45438a8b079e111409b8ec4928707ec2d38943101205c40fd85a70be203d461980a7014a021451b8ddd026e20344de89dd11f236d41b883eb1d5a2adc1fc8a8b079e1112756c171108536d62d385f101ea28dc0428ddd026e3ab47788db49d5b27c451b8bf5150e3c141b8494383f618ec54f8a930b4e05c44f88a37011201a424e8f75098e130424a8a8f0b0620344e28809136a2fd44a184dd08fa2a8c78a8f790c6e14943c186f30df21ca47564f79810a01947bbc0c302d93dd60b8880d138a26d44cd8aa7093a1c047b9c79d0f3e20fc55b4f718032131c08885f09edf1f1441f4f6d8b4e20227b5c79d0ed13c6e23e85ba9e2b27c451b8e2d10113ba678d8846987b0e0c2224c3383f6169c0b885eb18662adc0b881fb0b4e20344de89dd11f2179c07a837101ea07ec2d380a7014a0fac20183f9150e2a2c1e784451d8a30f41b94ec5810a28dc0888ddd1d6302f41d64c3d93e228dc085838314fe092455384c7187a3b12619c17103f6169c40689bd13ba23e42f580f517c5302e1f5884297c73c6c4214bab87d610ca352c58309ab074435a41fb82e202a4052806500d213545f184d5153602a405280a30c922a7c3528ab31d622abc0fd8a970cb234cc4068f15151e26f453d89dd12ce17442ea849d01ea302a0fdc17109aa2eac55186a51566029c05189f1146e01a42cf85e70bd63dac5538efd098e125c2e58815019202d44df8c3d003a276440488ef04020cec0fd8c3315060a3c774834c9ed705c426a8a9b0d4a2acc4128ab70b3e179c24e880f138a26d44cd8f699c9a1c027b3cbd510113d9610c834c9ec71eec41f4f19983a25b2786c0a9014628dc04485050a0e121c2684eb19e322a6a731c4cd0032)) (q (ReplayFast.packedGroup 6 0x294c72e8a629cb73a9421c87c1068a1d1440d8819070a18042fe8d79105a396a656ccad0b69396e400819505b60fa221ccea5107e210434286970d3210e472d88190c02106417e87f90ffe1e4c2cb4e5b9d4a210441f86970d3210e434287370e861d146bc8e5a99af397466b8a529cb70ed420c82fd0ffa1dc43be8e49971a38ee6198aea9bcf39745a24d798a7e165a21cc41107c20f8c21c809713d6346c03b853f0ff935b604b8c2f19df1a644214c33843221fc74e4be594e6025a4afce630be1257600c801b1cb124de4e6887c90ff32941a44873894e2122438c45b0a4921263808d6d0dbd0a76551829d0eae2acc0fd863b0e2618fc54985cd0152028c4068e7b109226f4236847d14f618744ee8a8f09fe259c24e8e1890932a9c38981fb0c7e2a4c3ab863b153e2acc4068e7b137e27044de846d08fe11f423b89d9138627744ae88ef12fe259c2db88710cc6212455b4871951e045c5538a330152028c04c89ed0ba2175435586af093a02b42a6819b02f614042598735126a24dc53f89d1137621cc44788bb00c6036c0e98863842a212e1e08348909305c478e429d8e2607ec31f8a930eae2acc5518a33013227b414e880d1cf627144de8477136a2774431429d8eae2acc6958713093a07ec31f87570b9a18ec5598a9f12be186430e8aa3152602a40518be51516203473d89bf08da11fc4ec850112ba16dc14e8ab71d4a1c4c3ab81fb0c762a7c31f85cd15262acc4af861d0c3212745f28a8b154639ec23f80a3015211b4280880d137e27644ae85b7053a2adc4de89dd11f227044e1897f138a26d44cd898b095a12bc37e8aaf0e9a21242ea866510fe1c0c619884b146602644f6837d150603445dd484b847e28cc05380a3013227b414782090dc21dd4031884b10e130ce519809913da033c5dd487f901a27044e1897f123627144da89b3137e27644c58a33013227b43d1808310fe27444398c330d6a1f743f086e11c2e018c0bf8434986702644f686a9039e018c3ba831b0fd921260fd863b153e1c4c25684af02e228cc04c89ed0b9e02b435781c917761c0c1b7879d07d6211214ecab3154620344e089c312fe27144da899b137e276446084ad095e045c519809913da198c2ea86ab0d5e02b40e481cf053a2abc3cf8c230e050a762698a33013227b43ed87470b0e29fc4a98955139a2744424887d10e6223c004808300c6036c1218213053a07d25f2c1fb0c7e1d5c38985cd0c762acc54f895f0c32187437e8a93015202940518be5156e198c4068e7b0baa26fc23680f513b214044ae85b70192050c1c18e3b0e992f9655986fd0152029c05280a3102626fc4de89d913ba257447c85b71d4a16d4064846d0a021d341c1844d1e0e050a4b1c5b5195e1b8a4afcaa3152628cc04c89ed101a39ec4e289bd08da11dc4da89dd120a218e4cd896718da3bda3abcbe5155e1d5c55388631546257c38981fb0c7e2a4c31d8a9f02e2021c0448963150630cc55b87d70cc61e7c6038f21151e12747668aaa98672abc55388431ee6398441787711af1258e5518a93014a028c042806513e201a44b18ab710863dcc61989050e02265c4cd89d9136a25744b685b70bae032406b8f5e986712646f1801908be16b431b8809074a05b24b1c0a90146198c3cf8c07151e3c8424e89050a0a11b43a485b514fe258c6778e9e92d73c642e8486392be2f9438981fb0c762a7c3ab8aa70b9a02a40518a370112218c54784a712d62adc61986631e8d25ae4af8be50eae05c40438089107e1f4c7888f531bcd257e5f28aaf0e2607ec31f8a930c762a7c3ab8aa702e225ac4218f7307d6257c5458c5d15063cdc53d8617070e2a3c40d8583094e3824551873f14fe38b61248e299cce1c1a704c47d09ba37f665585b492bf25ac0fd817110860fac3ab8aa717ca2abc7b9863b153e18fc5498aab12be265c4ca899913b227744e1898b12ba26b448b8e2d154616d423e8a8f0c2e37f453d8a831aa60ed441787711cb61b841048e2892bf2f9455781fb0c762a7c4b5817110860fac3ab8aa71ee61c4c5558e4912ba257c4b089d9138626d448c89af1c5a263c5518f3d151e185c53d8d53076a20bc3b886e10dbe1f9c104831d1c1229fa724cbe5155e07ec0b88757154e3dcc389863f152602a405187010b6a1274253846d151e3aec2804e2d9362246c3c1882f076a3d8440d873d0e7e2a3c53f8583063a3b926bac7750dc1354e0e8843099f3198c767496b8eae2a9c5f28aaf156e1e7c0fd863b153e1c4c331863f152625ac5458c5d1db6354c541496b8e2607ec31f8a930c762a7c5f2896b150633e46a9c9df13b6270c4ee895f12f637f46198a8e99f31c4c3ab8aa703f618ec54f8be5156e198c5578c578f3e3b3a4b5c7130eae2a9c0fd863f15262adc5f2863b153e198c557879f1d9e029405189df13b6270c4ee895f12d625ec2db85d50d5e3a44064811901ea050c53d4be59d4a07ec31f8a931b8a2a8c389863b153e1d5c5538ab71aea198c3a18c07151d263618e87ec920b02a4051849d094e3be2431c73d0a0e141424484d08eaf2aac0b88f6f155607ec3678757100e27c451b8be50c5a18bc4318905150d218e15a876d105a0ec23abc1fb0c7e1d5c7118a9f18ae2aac36787130b9a05c4404898d0a4218dc7bc83a51d5a206440d8e4910c5) (ReplayFast.packedGroup 6 0x7042224fa1840207fc1d54f9f85720eaa7cec04d0c2e05227cdc0fd15853e665298a9303b6025c25f8b590d9e1f1c38b4f97808601345618f9581fa0492797c0b51e5d3e4630b881e9ee71f144234ef996ba2d4c3318cba9b4b294c5498a0d169e3be45ab84c10e6a2ec47b986c71d7e1c745ae823f04b236945af880f137a277447c8f8186e603d47c085f09ee728345298b4f1df22d5c260873517622a4c6d28b5f1ee617b42f886030bf63e441918f809f23111c22683cd036207a25d8c803175e2ec27c3c23f06e53be65a78a5315263be43a08ebf16ba3e446d2c84110863e1c34b804d1ada0c8c6d24f938e06244e3d087a30813020c48984089df32d3c5298a931df23cf45ae8f871f232d7c7c58f8f96b60cbc7c6c3cf088d3e2e3cf880f138a26d44d983cf088e0c3c74187e69f133d4c1d64f879082210c2b786990d0a35b41918447089a0f340f44bcb8b0e2f2c0414f8194a62a4c7c08825012e1a445a84f85900e2ec47c1c2b507553e063468f7f904a2d427bec56f012d3da625c85ec9df33be45a78603009a05240ed8f689eeb0ce41d54ef9969e294c5498a0d01ea3dcc3a08ebf16ba203c4de89dd11f20dcc11f8ef91ee93dee1da8f7984120d2277cc741021a180c026810b052e0a541918225012e007425e8ef89ee7294c7b98f75879e112475881ad02213dce5a7810d1ed301343018a53152628341e7844708920c8c19481e1012e01dc25e858909fe12146e44eb186823ac27b3c2ad17d53d8625c85e697c32104421869917c13d7e34788469eb708fc1474f538356060c0f44f47809a07943098148932b1cfc40d485d90ba265279ec7491d7d20863a488209e5f0f241e680f09e3b2104421856f0376025a5f0cbe116b13c662ca87fe9e23198c2ea4ef98912140a77bc48f0de53bae1d983ab030e2fa2772c3c908893b6e041893710d135563b887ec8f231e446aa4eb5818a3ad2764c79d07d6294c5498a0d1d922d7c41d882516a22fc45298a93141a2fac31d82ad16a62f5c3318bf5169e0ec42d3816b1ecd3b2620b8be09d770c7c752c083126e2392748c4b111ca24ce4e689329cc31f145ac4e5f80e601c43cd441d837206f4625441b883a024420d4d0983a239e42188d0912cd396e329865100ed373e3268dce9c5b19747384d798cc21acc69cc54d0ba1347e039807507d133064078c9b99361c12623c36506c206440774c2f988e308601786f6887315042cb426188720984045808d14863084617882f0efa29aa617c3df1cbd308613088410f6a29aa4c7c3ed06dd257e3a28e4a84c33b0c7528cc11d4a39a47618c2f04c21f0c17e883f0d0a35e43fe877d163a3a947348ec3131e09843e182fd107e1a146bc87fd0efa177e4148b7689df11f459f42619d4a3b0c2ef8e69012e1a6420981af037235ec2778d7912be16a426685ef0c0a098461087371719308621c8c211d863a9404b86991af6206c1c58d391cb53086401874510360dfc4fe8b0117621e343f7c2250de909867618ea5012e1a646bd843904c21d1440d837f160909867618ea5012e1a642ef81b91cd2257c2d484cd0bde181441f879d189606bc2778413185e0fac1308b5715be0aee1248c2084c33a9473485df131e3b0c04b8699107e35ec1308807100635e471687ef105e065432a806f00ea2ec415d8d1f040d38b640d838b1c5a396e417880107ca0cc2716c82d0f2619540c983671a3f0824733896292bf1a6441f879d0372312c6bd8ea51d8630bc1f585df1cd2257c2f585f10c0a12746ae84cd08ca202468f882f06b20d4c731881b0e8a2e3472d8e2d15d525164a28985133a1c0272dcb57168a2b345748dc388fa01142da8cab09c1347e3ce87710f1a1fbc40d837f171a2bac7168b57168a2b3423e80450dbe347c270498f9d863a942e6868f0b4e210c41f8d7b1b861f0c04b81b5037218dc2f886431cc110e62ef8ec31cd23a942e6834508721a3c2d38843107e370c61787c3012e06e44af4439868a39a421c898f1d22004c00a89eb14c61cdc3c6881b103220bc2fb85fd032a373472d83d70caa398c29f823505022002748cec31d4a330421c898f1d8639a47528c2f1cb620bc69cc78d1719177e7618ea50f763d8c698872b10821a642ef871f19af00fc69c44399d863a943be87b5105e210421c839f185e1dac00a8dd4931f3b0c7348ea51d7617dc40c8e91131e1d141da8ecd19ae35b275dcec31cd23a9475d8771105e3b2472d4ebb9d863a9475d8ec99d923b363e1841510813b265358d6c9d7739a475d4ec38d2e30a275dcdeb1d5b2c4474fc82916a137ae6f58e6788fa2d1a724c03f060e09724c7ce691cb620bc3c6877d0ee23a9440c87450fde20fc42086970d323a447338411131e3922748c59f1bbe38ee015802f0b95263e5758e3b04321b844c789b512c23a241db8b2718322c92744cb1118322c3a724cb19165e0edc7244e698c02343272dc4390f861f043da8ea50b9a396c34785a70c86210c6e18097036a06e431b85f11cc311842924e5b832a3a9421c87c10f861ed43dd8e5b00ea29ac04b8699108606bc0dc84ef1896195266bc03d0082293c66b8a3e9cb7065472d84390f861f043da83451d4a0fa473086991ccf29ac04b4e638e6e1bea730cea50f821f0c1da8843086e104c40e881b012e17dc39b8a4f147e)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe42b18800933302ec2078b5f152628344cc8437104a2d4467d8b5893332d5c5ad899916ba02ec2078b5f0f3e0f3c77c882f1b322a4c50689b10fce0c3c5ac844f031e2f1a4ccc38513323c7459d4999870a02ec5498a0d13322d4c1e78da5103a373c36082dd089d266677c840f16be1e7c5298a930816103404b854907d62a445058a51141a160c7c289c31332350c6a484a709422d3c3f289ad13ba276c41d8e910cd22d645ea80ab17753a462078b5f14a62a4c205840d012e20945ac8b51079e147c6758ec91d213e164d88f849f0f08fc6654f818a3e1b3c3e387669d771b3c3904e91874e1dba740c6691d7536a62d385e69adb01340a549c1847e127438e49b593922042478c9c311e126ce11786f493371e143b385370de5259e0c483ac91df06dc1d640bb81762d6c1978a93141a0f3c225887d9b5220ba13cc77f0f0201da05dc87d16ba02ec59d8811138a26d44d98a93141a09e41e78f8716a62d643278bee88130ab41d5427990fa2d7405d8b3b11de20444e089c312fe10243ce879f16ae2d643678967051a09e438c4967879e2a4c506844b12ce078c5e38769055a373a4b3c44b03822d4c49bc5830d6923be4778b53152628347c683291b9d23be4778f8e91f324dc04148ef90fa2d7405d8b3b101a27144da89b30b0623bc3f5830f1f1923be43e8b5d01762cec40689c5136a26cc2c186a708122a4c506879d0f3e2d5c5ac86cf1f1a0c3c19487ed0ee21d9c1e78449031e14e45f58654914f0b5c15c440996be21f45ae8f8107062b0c40889bd13ba259c2048b531f263a045a744d98cae210a204c87d16ba02ec59d8b5f1f020e0c561837715f220444e38985114e26f44ee896711f227044e1897f138a26d44cd89b3137e27644778edd14a62a4c506805108460e545488a511f0e2d6c1978d6d169e03f41b8837305e608fc20484d9076a0d2410482930e5e3a4226cc44b0382210c092865709b217626b6c8431d9a1a5c6b64f878b063e1677c87e49f0321f45ae80bb1f0a2be440789bf137a27644ee88ef11f23e045a98f93169e3e1c1948a93141a373a7c3ca5315262834223844d076a07941a48ac300a2082407e8f87051d3e4e34288429f1715cc3594f8181762cec43e8b5d079e111c224830f065e07047c08b5a9f131ed44204f8590fa2d7405d8b3b14a62a4c1e48bc5088e11240d5830f065e0c8c0e08b5b012e3e045a9868910853e062c1880d138a27044da89c3136625fc3f586b30f3a195c4224f7d8dfe0dba7bcc2cd06910bde17b82f506dd3d9e3318e7888133d9c332866108113d9e35985d9038e128c2044f479ef21bea78cc6631a6521e6031897710f13a466748b5697eb26cc4da898097c306c42264bb181fa0dcc75185d890fb2a4c506838510f9262e2fe881c90fb0f3c417844708920b742a3818f00ed075e302881c81a703d41b940bb81760e145ae838315860ddc57c82650846134c5f08b5f131603f440989bd13ba23e41b88a5114162a444e38985114e10142038cbb0cc619c4041888310fa26a44e688bd10d2012c091812501a6075a4c5c0bb070a2d741c18ac317c22d7c40783cf137a277447c8a0d14a62d3c4c58b570e6a13045d88e9117ea17ec7a34e9186460ca413c871d100a1b3c3698f9e97eb2a4c2258f671ea620141d787170e3a0c1411f8f80931702ec1c28b5d0706262c5ad8ac317c22d7c4128b51152628346dd498b969e3c6413284d301760e145ae838315860ddc57c8be116be203c4e289b513360f3c4c585fb1efa1c024c5c42315862f845af8b53104a2d4440789bf13b227144da899b1366262c5498a0d17ea37045aa4bf5952229445fa8e909efb12747a3ca53141a20945ac8b511f0a19ec2f34f1981760e145ae838315862f845af8a930f3a3df45ab84c10e6a1c7c38b8f4704f220145ad8f19079e3d9a7bec79d0f3e2d645ad832f0e8e1df43fc4be197c2204c4de89dd12ce3a02426c84d00113d9e7c4844a9d033a044214be194a62a4c5f08b4e9eb712742f74cf399e6203a5edc31f00c62f6c4734c8999120eaa497c9bb125d3a466a182511d2235225fac82516a2294c5498a0d0ee22d647b383ab17ae2fd27a3c79d0f3e2d5c5ac84c11a453cbe17682eb06dd3a4637086df0fce1f9410d8453063e15ec748492d93a224b277cc7711b4b0f3c41740bb9b4a2a4c50680bb158603f47a3830f065e0c8c1948b5b1e3a3cbc5ab8fab16be373c77c4f2f96ba294c5498f2f1f162d7c42088430d163df27a3cda501762b0c07e8447089a0ed41e481c115f23c745ae8813137e26f44e389d913ba261447788f9114e0d241b98f9704123d6a78ec749103502ee6d28a0d1f260c3c197832316b63ea478e8f471e5e2d5c39a8f9908923e945ac83c9079a1b3c0788341017620227d5ce6110813cbe5ae8b53101a26f44ee8967138a26d44cd89b31522282c5288f2f16be350c6a484af095a308c77c4f2f9522282c528884110861e7432b87eb0e061c042bd84ad1846175278ecfa9009a36945298a93141a03d478e8b5f1df2184c0f2814b1e5e11227c9c04d1b4a108c1ca8a9114a2111c1da83c915f23ea45ae880d137e27144de89d9136a2774477899b11f20d241048299051e1cd43a3823f16ae2d6c1b98d4306de04147c94fa98e923e427d3c1f904753e9602681429f47) (ReplayFast.packedGroup 6 0x3ff2807c58309c540363988818a017028404e86b2a013194c3289007978e32e4417500596fe2d9432c8b72a0072a6c00a8011002625ba800c3b71fff0c7451f4009890600244984ffd870e20727fdc8271ff320a45be4ff7913622027fac5390a8611aa7f9c1d31fe3216445e4fef801224ea7f6c47f0b6933c64e2824919e13fae57e865915f537be06b8dee9fd30edc52d4fe7904e209458a4fe59fca3f9c5b8866d16c53f9e32e866316c13f965c48b6f0cb22df27f1c2a70ed53f8634b869900293f7e2b0856b0a093bae15a8eea9fbb16042bd8e1a9fb7175407e8ace9fb303ac1ee83629faf06dc0b74fd5836207a27e9c3050612081a7e8c25b0e4109e615a82790ed13f3e13c87669f9b02542b38fcb8ede292c15b4fc98ad6159c2354fc7808200f42f64fc58ad613427e1c0930ad604442f64fc181221a82610c02d18413efe2c1804509c53ef65788e2f17353eee04886a29f731b5c34fc33b10111a6e34f80930d353ede047808b0d453ed62d186d510113ece2ea8ea306e53ec60dd81149f5f1b4438b4fad86c60da419d823680a7028c0294fab801600341a14f998036080c291876e9f1b064c2e54f7185a21da2535c017067a29aa75ac7190e4213c43aa4a77805a00ac1b44a73808200fc3904a6f8ed21be4521c1f9148529ae0728a6786ca0d8c16f823694c7182c52fc731103d296e10c834894af0fb42174a538a4211aa527c73d103d292e3b382d70edd291e0e8843494870b4c11a4a3f87da092451dc36f146f342c2174a35849209c473c804893d7085c37049e78b523dc200eca290039275e50889d693ab28344ea49d3940a274a4e8ca1913a1273e51689ce939b28c44e649cb944a272a4e1ca09138526ee4fe89ba935327d44d44985944226124bbca1d12ed25d64fc897492e728044b9496f942a25ba04bc9f1012d255e4f8895692a327bc4a8403b805200ea018c9e90061245600f891493bb00b47cc49d985f23e32029c02900a5013e014804e80a300a4028404981360122023c09b008d012e04d804a809300cc02440478066011a025c0330095025e4f58096802b005404b40138026025a008c011012d0076537801c93af295c00e49d594a600724e9ca4b0039274652f801c939f29cc00e49cd94ee00724e5ca6b0039270e527801c9377290c00e49a9947600724c2ca67003925de531801c92eb28fc00e4973948e00724b7ca5b0039255e51b801c92a328d400e408d811a0072045c08b00390106020801c807f00fc00e403b80760072018c031003924564f3801c811f023c00e403d807a0072031c91500c5002648a8008912b245444a48b3922a22ca041c9770105215e4bb8856929b25dc4a64877935221da42cc9a910b121564d48854929726a44ab4939935224e2474c9a911d121be4d4886e90a326ec42848c99376232244dc9bb113522464dd889090db26ec43648c393a2230a494c9d11295231e4e888c6911f274444748c1939a230246fc9cd11bd225e4e688969117270c445453393b214ca22bc9d908ad07d64ec81f4830327640c040b393b202ca493c9d912e9241e4ec890691072774441492393ba25ca442c923110921ee491887a9153248c4544889930a2222492c98512dd20ae4e9882a9187273c41548c1939620aa45fc9d7105522d64ea882a8a6725442994457924a115a445c92708ad2226494845683eb23040fa4885918607d2441c8bf03e9060645a818081672224059487b911602ca041c885010521de441808280c721ec031487590ea018a42cc87700c5002642c800890af215c004485590aa0022428c8510011244e3cf8912984700d46114bbb806e2eea43ec0a510f9030e0618eb4928716bc4a14f71802a3dc277dc5af1df5374e0208dd293371b244cd4fa987123ea27d3c73f19c13e761c48f9c99eb0ce467a4dd98da63762622c0411889041e01a81068643027c19041d3813a074a0eac09d03a9037601180dc863f027c18f421d804a087210fc025043d094e01b8252896300e425844b5807212d2259c0390965120e01384828903009c240458581421612620c6d3188101260108048808f008402345878142161a025c0210095036e01180da9d7f1cf475f4f9985a63e9a7cbc37b1ac93e360538f8c887302a421c4d5d808235726e6c02f1b9937260178dc89bbb00f46ee44d180821342265c0410995133e02084ce899b010426640538076014a2cec0a90b39165e05485968b3702a42cd459981521662076c02b01d903be01580ee81e300ac0784333814e0cca198c0a706610cde053833683cf02940f3404f8076013a0f6c0a503d9014601d805083d302940f44c3f808230fa088c03d0221044e01e811284bb00fc12e4115807a045224ac02f092903ce01580f2866b029c19a423d805a08f20f5c0a503d5097e01f825e84c700fc1314499805e126224bc02f092d126e017849a847700b411d4237805a08da11cc02d047108d601682349ea702947a948718a6e21c26f1c02f1bc53e3e39f881e9f1b0b4419a4ec9809a05225f8c0fd1e05266628f876c886f132439040bb886e02ec2078b5f14a62a4c205840d012e2a4c506882516b22d4436787c70a3e2fc43b34437933202ec764843716b23e163be882e9d9326641978a93141a3a461e7887d089d33ee0f0844e97ab15bc2b087fe93b7)) (q (ReplayFast.packedGroup 6 0x116426851a983120ec28d3c37117f32fe447d51a596720fb459151a3875a0b541d951a199fa0ec418188a6a33f08c437a519d9cae466e68e89aea3330dc48c083f711f1465e4a086e0a32b213c4148b16a327213c58b5191953e004c00889d097a3084c5e8505f8d9e417a8c7c03917ba46128c6c3791ac9462e34b87cf108d46260d98110a30f1b4436989caa30b155c8c1c1a9176946061b882f306e545fe24f85d6a2fb01342814fcb900a3f2a8bdc013002a00f28bcc1e5029545de7d88144a2eb1ecc38c51738bda15ac6ae4e75892639d2866c0a1013643328b8c77d173d45be05a80eca2db0cb43fe516b81ae43628b4c0d110a1432e0118021142e320486589f2a2cf22a44b840b1915602c28b2c315085d458e2e58647110f13a422c84968ceb221c33a4a15a29e18ec50a516188c21594265515f8c2242228a7c64f229d45762b986c4a2b700cc01b8a6122b3086413751578142027c3f54ce78f2e339a8aad0a104322a828a9c47909b945463248a0ca29f2fbc1f08dcea29b00e401a85d6a297018c4ac506188fe1dcc83050f78d8e43da8a4cfe916e52f0e2fd8bc2a28f11b42da514593561eb28a1c86b00920914138514183a210ca89fc7750fcd44f6121870294af295c7f4513b90da21d252bcd251232295a89cc865130d448689084dca26f1aac0cf86b4a26b160429887e4a12b082484a5133893e1742898c1cf0d5d44be31f8ffaa25b02b4083512b85da09c2894c617149d449e37a86f90e7a1252892c59f0b423f92891ceb7167d3f760508fdca24335cc49e511f8c0a207a88dc0452235297e30b8a5ea23b160c3f5511ba0d2138c23784b4a23318045e15117876e404a88ac6cf1665444e1da834aa2231dec379510f91220372886c6f92217290c3b6510981b216da883c5810d5544160cd8370a2071c8c363878d0de93fc635786ab0336074c2c08ff0a2030fcc87fc3b71aa53c0e07a8f02a1fb1b5c40450fb836e031a45ec1d310ee22f287ad0f51021414602284e320a2139287cc0390066403c52650f78e4e34f287ac9c71306402a879ca8d21e3127427150ef8f061be2876c04709c543ae60e8706a1d3092466550e78a6a165a872c47909c92a0e5418011002a004c4dd50e3a08e1c0a870c59f0b9506865ab879f16b502c60d080b102b5437e2bb84a309c543760d2819d0249436e0d4866117694366612834aa1af004c4ba50d58026273a161c1f305860a7a869c0ad0ba943462bb86b2914b008c01088a50245433e24886faa19b139454650cb91ea344c09150c984162f4a863c0b10ba94316068834ea18715642e85063a0c643064138b0aa17f2c1c3cf8b02a17b03540934dbf9b7e20ba85dc8f9176a39dc2da847f08ee380c067884ca1731cb469e50b7815a0dc285ac4c10be142ce4138b88a16323d465a8c18a15f1b2437a50ab91f2220442890971c0542a60ff82b6a0e723541365063a0e63fec4138af11742418c56a80d7215223d465a8dfaa1530d2c1a683b5043231bc5c95063904e2e845789063174e28c455b900716720edc08b8ab514ea28bc1ca90a909a6185c8068b9b21562e4c10c8fe911e623d460b8ced196a1b8c5f5847f08ee0afc2db80d901a2380c43a8bd9215b21b4121804904dd42ae63787830d921cf437a82df17d542a65188ab7200e16cc5a68e5d172631bc3c186c91a3e2fac16a82df17ae125437c5063904e2e845788811137e34948318b391fd2381c5c982090f061b2478b86f8a0c7209c5788811137e349482083bf1a3a26f455b8ab514ea28bc5188dc11726086483186e3069a0e6423f847701a2380c5ec82411105429e1db907ca14b185c84450a38c0613042f650a18136027c139509f85de0bd4136509b902226fc654909aa13b23e4701847f0b75426e47c88811c06425c428909981a239da84bc4730b693fde1b882f71fee041a84ac46d0df1424e4be8eb69cd739ac0a1509188fa1b92847c601201942363cf8b30a117035c78d50898e7a2062843c6f90d922892842ca1103ae27d2841cacb16ca075e1c381d6a10328743c18a24a0ff185c806507d81ae354c696834aa0f71b5c1558768a0f30edc83bc1c908610efe1df907581b20d2a839cffb104e41c631f8b5ea0df06c4225506d802a004401f506b8d921e1c37c5069808a1392833c6c70e461bd2832c7730b021f92831c2191989418610c86e4a00f190c3229006a0bf1ecc38b505d98de2e8282dc7831741334e6698fe8a0b32cbc3928b30a0af0bac47c50558ee238f2829c77700c62692828c4530969413e2fb8818a09b2a945328e1aa0970864769504983a20492769cd1d1a4a1b8c769834ca08f091c1218bb6925723e449550458afa1aaa821c6f70de60b8411a4ddb9bb6165a820c3bd042a0d2281fc933125540f618e8a46a06b40d472d503b863a1faa81cc6ab206f2e742c18b46a06b1e64364882f05be0b5437c87690eda12342b48dd4a06734042da5031905e14e4814502f8906036c44a8930a05b11b41048dbca0571b243c1882f0de6150c814c1950ca9409e2bb8e1aa0270c742174a9b95362854809502588060dc2811c56d099540863c186f2a03f2d1c5048a8f2011407636387250e2d406e18e8e3ca0331e3437950178d8e1bca80acc251fd1404e8048b76a023037442a889282af055c5e94ffd8c1e) (ReplayFast.packedGroup 6 0x2c31d896f227239344e18611201a3a1c0178029001e1ae47e284fe9d0f47dc743882514613a1e42191f107d63eac743838113e947de3368a3123e247a64148a009c9b1e1c3248a0d1422002c007800d0c7625bc8fb8a1d08fa16d44ad8bcd1ae6393440c86150d6e26a473c866d1462210c8bbc3eb1835393650887870c922834005913923ee28740158029102e47a432b86bb1c9a45dc4fa51e9a27228443c38649141a002c007800d0c7625bc8fb8a1d08fa47a4510873312ea16d44b08c170dbe258c3b88219105e0d4c4fe51e988fa16d44ad8c53094e301c380866d23d147de4029200a27328443c38649141a002c007800d0c7625bc402806f005a207430a86110d6e26a4504913923db47dc50e51399c9a19b451891f12271393623e8e6f0b691e1e3c3881d0f0e28447268a311432002c006800f23da20149098a0d242a00749028a21242e282475b897f1a6a486c90092031439486e4028c212433306450e52178e62206a902ca19001e0034005801d141a47b475789c30c2e26a490291d6a42b28348f68805103648043a18a1d24062822909ce4d14624846005800d001e4832907c77d0ecd1e1e5088e4d1462002c006800f0f0e483631f920b904a25ba904c47d20663ada903c1d11b4237ea3c3ca19141a01bc035865523da003c006800b0f0e26a4902834306f63c945025205801e00340058339181e26ea901c00f001a002c603847d144216d43958ca921260072900c00f00de00b48fbc6db2102449a3c3ca0d100a01b4007800d00de002c01683870f0e0e2450289bb12ea272c8fb8819240228743c19126a403003c006800b0432258c23e89c30e861cc400e89850f3e30e28fbc00f001a002c1c48975100a205c30b8c21141228748edc47d1e4708644b14e4d94222864005800d001e47b4402806b005600a403791db23ee0ce44dd8fb11c9a3c8c5068655181e1a4c34a89f5012e0e1c20a91c3108205143e888170c2e26146108a09180e2872791ce4d1422002c006800f23b628648f68807100a38ec305860f102e28244d480fd1cf225c4481837306e208fc1f588410f3a15bc265871d1e462612726ca1123ee002c006800f23b63ec450c91ed103a39344c292010c16183c50489a9094e37d407e897112060dc41f588410f3a3c82900c00d0016003c19c89bb00d600ac014806f141a195460786930d2a18ac4fa8097028610540f58841079e0c141d74e4d80160034007881d103628448ed8fb1143247b401580290e561cc400e8a090b064804506861b1c9a050c4bf81c10d594806007800d0016183c4d480fd1cf225c4481837113960fac8ffc7c5108147de508800b001a003c8ed880700d601bc8fb88410ade47fc3e287d10f76025c34a86551c76183c4d4880500da01bc8e99139105e205c610879aa3ff002c006800f1422476c50c91ed100e01ac037898523fe1a5432a8e3b0c16183c50489a91bea25c44818fab227203f41bf8373049225d28ffca1123b647dc420856f23fb025c8fdc7cd144947de508800b001a003c8ed8a1923da01b41f581bd23ee1a747d5878723f33a1c4d451f7907a20140068fcd144947d639884caa3b72014036802f00de00b441f91f123b61f143dd91d3105e1e6c39286f6a3b747c441f8a1923da201c035800f001a01bc005898523b6195471d860b141237d46bb897f1d6e28a48f9c7b5144947c6421883f0616105c8f7c0970f9628928f6c807001e003400586570cc61964518896f107e210c8f6830b23b6105c1d280970ad218da8edc84323b620fc18591ef100e10648e98093036a20bc3e987590c6d476e2078fab23a6476a8f6c807001e01bc32b8663146220fc42187c50f9e1f448f651ef900e003c037883f1af6210c3e187c123db149404b91eb836a18da8f4c79d23cf20fc51851e5801e003400587450e8625d472e8a08a3c7302410d821301b2478623f847717a5477e18e8974a3bb1be450e4e4d801e00340058d351aee3a842da847d143a1c9439f898512ea129c6fa82490cae393438351db86f629da8ecc33923af209c50051d58f8e3f2a8e9d1cb00d6003c006800b1f560d4c8e09139135147460da8418a39f27f419c8972a397003400591caa39b01ac037868f0d0a472432a51cb87be0f3c1a151c9900e17dc71d51399f562804007800d001629dc40e83b507be28141f691c90cae3a1c4eb86851432074432b800f001a002c30082611412007475b9139086147267d58a7707be281450083ed076a206c40e8807001e0034005883f10860c2c8e484191432024c0dc91cb13ae18042f8870d0999472e0e880fd1ea947262fe86111422282407e83711202249470c84a7238f28843e28a24a38b06bc42151c1903a00ac014800b189a47043028fb10286470e0d881ea8f0f0e043c383e707be0f5432187570c7601dc00580290056280440e8605104e28c48e08fb10d2a07ac0a151c1907e210c1858419037206bc0a1478794ee1d5c5f547858f0e1e1403b51bf81d20d8a8dec3b506cd218643085d699cb339427151bb849203f425380451c3225b44b88ced1152240c138812508520dd28dcc4ad095e2eda8dbc3e507ce01da628c82f07ca0f9c6284d85905e1bd40ca8d84a36b256c4b28bcd11520dc42138120a3670fac1d651b18cae17428d7c0d7195946b62ca8504a357))) (q (q (ReplayFast.packedGroup 6 0x34005883f108206f41f5922b08220de404b89a90d2e2fc45084cb1801e00340058827139625cc610c77d1b492f863d990b88d7b0d3435bc6dd0b7517860e686b488770034007800b0bc2275421d920d146110ee21d8cb10d7a47e421d8cb12456281401588070016003c00685e113aa38ec35c89cf00d600a43e0883f0cae1adc34b8a19238628444088e71137a39ac4fa45e1887617846108a311b6e48ac42088430f861f043f88be1012d48ae2078faa9b6f17848e5882e98430034005800f0bc248944e28c1d137e34744028029005a30846db873b065e1d1c3978a1d051e28244c2823f08fa1c0c36f89cb0f3a1dc43b4830104c536de006800b001e10ec4dd9225137e3494402802f005a25d46db83b506920864914ca1d0df21dee3bd8a249b6f0034005800f087626ec2f09225137e30844ba9229138e344c692844f038248ac4d480d71b6e0d344e182190e722872915c5e1001a002c007843b13761ae491289bf184225d49148447089e06bc1f589bd179a20c42d98805005600a40f2906312e6102c12e809706de09241b88a2101ea1cb43de81470e42132430c52299a4a2014017802d0fea1be450e8219244f3ccc1a44c21801a002c007843b1376178491289bd179a271467689bf1a4a20146108a1d1b2a25d410c8349069a0ed406b89f5244e0c3c136823f001e00340058975100a092451087190fe220ba913c00f001a002c6ca8975106210ec4028447089e0fac0ed906312e6102c04b825d06de092451087bd0e313656014802d1b294896007800d00161ae490ec80d139d17862f083b52439488e2608a20a4430864613521f837a06dc1d751f9812e3b347d551c58d1230a27aac1b902851af620b8faa8bc30034005800f087626ec35c89cf0bc245ac4d445e1801a002c007843b137628148fc8a3100d600ac0148f550d7a275c2ff85e102862f8e8e191c503d517862f0810d239220fa35ecf55140a003c006800b0d72273c035802b005220444de89c9179a35cc43286bd028603d42ea865717c51af60e0843107d6210c35e91c29eab2814005806b005600a40a58147035a07ac08a8f9307d63d528fcc00f001a002c35c89cf22d627d4007800d00161ae44e7802b00520fe440889bd13922f344328371086247c607a81c102853d5601580290296051c0e080f51ea93936007800d001618fc324896f0cba286221dc43b23b228c26cac32f053110ee6ca8a77076a01ac01580290876393434b86850d32286404b87c31082104450291c323e227d40a185e1216147c6007800d00161ae44e791d383a247366878430887710ec726d1f3107d10ee5088d9514ee01ac015802900163ec47268bf113ea051c0a186bd238610ec42091c98f861f0404b4bf1801e003400586b917e2273a726c6571422003c006800b005600a40d8814323f1365619c8a0107d6100c5188cb1a3e6210235cccb113fa1ae453b833923a632ce8eb8a308d7332c44fe833914021ae48e48a0d100a003c006800b07020dfc1bd89a912ea28141f68cb30c0217f440b8a091432308450e847d1b2a007418e8583228241a463a891e9b2b1ae46598601141247245068805102e308450e847d001e00340058cb113fa0dfc4ba8381135201142fe833914020dec50283ed00da01bc7878a211b2a165c72687ff0e320bec1984e4d8f7639327e1c71d0f7e0972659ccb113fa0ce4500837b140a0fb4007800d00160dfc4ba838113521ae48e48a0d103232cc5148e690e6e1cac5048a1d130a011423e8f0f84920dbc47d88ff1a3a33b46cb8c1d0dbe09c427287030ee20c3c2b98f0e9967003c005800d196227f41c089a90d7247245068cb314320dec50281d110320ce450083ed06fe25d418e91cd0866288448d8c770e623c5450e8a090b0611f48344cb3903232c44fe833914020dec50283ed001e0034005837f12ea0e044d486b9239228344038fc3003a47345108c770e622874504804508fa16d44ad8961179a365c1b88cb309c1473665889fd06f62814007800d00160dfc4ba833914020fb435c824906de23fc60e8d430e0628c43ce91cd107d3f0e35c8807001e39a43958fc2a16301ac01580290296051c08681ea9bd30864858834c99631ae46f488190bfa2864007800b001a18144d4881b239228344028c21143a180406b8a0908fa32c48f889f9070a28140e8921f23da007290fcde910361ae48e48a0d100a308450e88190c02003c005800d0c0a26a406b8a0908fa32c48f889f9070a28142fe8a1904c228c41fc907d076a20bc3be89caa3db160c6814de9801e1ae48e4880500de00b46f491eca43b20bc902c77d144937a69028a090d724724506847d001600340078de9243626a406b8cad99621b7c3b8882f076a32b290dc6051c030e2440e4de9a40a282435c91c9141a11f4005800d001e25d46f48e00a42b32d42da520580160034007873d0e921cc43a18a1d12ea261400e8219240a264c74e8771105e0ed41a491cb11e609245028ced24270c7413652058d72472450685cd11ba23dc1a680d7210a2814900c31d23ef09241364fc39f8617ac2f38ddd012613327e1c807001e002c7e18687099a37742f651f19c0228228f2c73723ca287289cc4a71c5d3f164218a309d0f11f48404e4d904e28c23c3c219063a465c48d842e8d731e1c508800f001a) (ReplayFast.packedGroup 6 0x340059225137a2f347d58371239e28649168649141a48fc07a89c71a2626fc654843b003a201c4f789e9003e49344eb85eb245217ec4d48a090afe15e45da8bdd0396035409384db0b75493650a9225137a2f347d58371239e28649168649141a48fc4e488651ae626fc65489ef13d2007c923924b1c0623e42a78d38a49714b42da5247a45e10c40bd85b6a45f05fc2db5229900e48a2916c0f5100e003c006800b020a03e491651cfa47e108c007800d001648944de8bcd1f560dc407a836f142a10ec00e880713d2007c91785831386490c8e78fdd020a03e44eb89f5248b180c2f551cf9f56003c006800b244a272443281cf08620eec1e191cea48708fc0368029005a0b9c1228251066a27e45108735052548be007800d00161ae44e79225138e260c9178a0d247e26f45e68fab06e203d41b789bf1a4a32a48ec843b003a20144f789e9005e00ac014801f005a1ad435581c1033e07440e789f502864914797831d085627e41be89bb069207c4855855b0cc23d3c083877124862262922c00f001a002c91289bd179a27147ab843b003a20144f789e9005e007c01687eb0fda0bdc2ad8771176a490e37c8bdd0ee6287291fcfab001e003400592251392219421d801d063648fc217522f900e003c006800b1c7618fc4b786b50d56074432c922e9f5728541f58fab1f8949064e38983138a3d5c3f584290d6948f650e90810df13eae007800d0016100c4b9833913760fe42038405104a20dc4b7800f001a002c35c89cf244a271c4c1843b003a27bc4f4863b0c7e286450686ab0d5e39dc6f9857b01b222f25f8c477176d2856007800d00161ae44e786570876007491289bd193e2fc451889cb1f561e0c50e8771138e260c5e689c51eae26fc6548d1d13de27a400f8a15140a0fe491c8827104a0dc41b7883b0dc225cc4b787a503e20ce431d9240942b3eac416800f001a002c35c89cf0cae10ec00e9225137a327c5f88a3113961e0c50e8771138e260c5e689bf195234744f889ef13d2007c91e837106de20ec41388250f4e1e94370897312de28540f88339248318fc50c89bb141a1abc10d819b217548f65f88a31106a0034005800f17e228c42018973067226ec1f5843b003a1ae44e7922513963eac3c18a1d0ee227147ab89f100d61f9c412830f24422854223924313f20e0c7ea4fab801e00340058657244a26f464f8bf11462272c402882f23963eac502876707f21e7441d4bf1801e0034005880500da2fc43b889cb105e3eac3b3876d0f9a0e861d082b69f57003c03785670c52148a5f8c00f001a002c21d801d13de27a400f9225138a26f44e48f57179a219492083eb107a0dc45f88a051f5648e43f387ed086610bc2a8819b02fa48fc47c8fdd116e49140ea4fab907a2fc45028029005a003c006800b244a26f45e683eb06de08fc187843b003a0c744fc828f06363cbc1b881bd138e260c32b924513ea0df47d58415012e1a2450c86af0d56073c91e52458cae003c006800b0d72273c07e8e7113ae1a1450c4bf1a456472c5f88a76a483003c006800b244a271c4c189bd1ae62f344e28c1d1eae195c21d801d10821e743f387e5061e3cbc9208a19248a491c4e99243249307043575247801e00340059225137a2f34797843b003a0c6c91e5245801e003400586af0382073c4e99243a396112a920c56f0f3a195c007800d001647644f789e9003e1a2c342809714221f442ea85d1130a041475591b8a47f003c006800b07720f048e7523d801e00340059225138e260c32b843b003a27a400f8fdd247707243575239862a0bdc3f352378cfe210a91aca112467196475b52318fa2025a8fcc93714114766403800f001a002c8ec810301ee275c4fa91f913aa17e471d51f9801e003400586b9139e47640568e76a3b34894007800d001626f45e6837107d635cc4df8ca923b228643248a0d23f228c42018973067230244dd51f990863e4c32b91f8a3b3003c006800b100e48944de8bcd1ae60dc41f59231138647644ea8e3b0bea28442ea86570cc63f128ecc00f001a002c35c89cf244a26f45e68371137e32a484c85b713fa0ce450083ed13a6472c8ec5231801e0034005843b003a160c1f59225138e260c3558657108620dc518522f93ea17e44eb522d93ae27d4914c5ff0bd548465ee81a7176947e62ea8a10a3b303440668e6b93fa27d46dbc37914ed212e10d884a99630acc3b4443ba44a26f4735843b146220fc32b8cb1140a003c006800b0d72273c403806b00de36dc342868f143219547388e3b0bf227d26dbce6b087628c442083eb179a0dbc11f83711ae620fc32b800f001a002c40289ef13d2007c5088103020a174424e8721130a094412791b888772014017802d245232c45029225137a2f344e28d97137e34748fc83f906de47647358cb1140a10ec007800d00161ae41c69211051a1d1c3978a0d1412261423e86df0ee21ff42b984dd0dfe36da8fcc00f0016003473588051962281491289bd179a47e438c898513922194014802d07f20dbc4e5824913f20a4c187842f076a3e128fcc23f23e70fe41b74e6ba44a32c450291f314621e744e289bd183a36dc512879d001e003400587b30e0226126dbc49d179a327c007800d0016201c1fc8371107603d432b85cf0be2275a658c43b196228c48f98bf1801e)) (q (ReplayFast.packedGroup 6 0x41543b34da7861e00bc014800f001a002c13d82630d9e1f1c3b387710fda15cc2c189c3097e14026acc00f001a002c6ca801d143232cc1e7835300da01ac014806f005a0a3c14c823f06de0fac1d683ab02de0c0415c809704c6147c39a87c70e2228242ce8d590ae1365665983cf00520034016832f1b2a369c147872f0816098a8ecc9c7130626f45e68383201e286465983cf10160d4c036802f0052003c006800b005a03d41b8837307d608fc1d683ab052a0a3c0d982f9065e045415c8097003a47640e081310d6a15cc2c189c3097a13fa8ecc00b00d60f3c1a983ad036605bc2d3802b0052052c3018c9910121b3c3a5500f99660f3c0158029001607948078449028617fc2068114a39f127c5db51cb8bee38ee2cf8e3aa38f20bc40d8663240642028bcc02b0052002c1c381d70296051c0ed8114a0f3287463b8a20a01f00ac0149178996716f4659450b88aa142a743cc63096516f674385bd001a002c0078841081e10442098a01012e1a4c30f4fab8e3e2882743c5bd107d39b66fa89849b6f12bc3804d51820a17522decd510b7a27f4007800d001636dc4e784131c9a2844421865706a600ac007800d001600b41b283791cda26a2735cbcd06e539362098cee8b7b003c006800b1aa2104c2de8cef13ad16f66a88e6b082601ac03785bd0caa1a54421461f905225ba2dec00f001a002c6db89cf102626f46b98a19032e00ac014861f0b4225bc32c8e790baa27d407a81db0b7a051230fc79d1c76471c007800d0016273c40989c5183a3aac30f89f50c1a393230fc9c71a2626f46b98bcd0b9a28644f789e9003e045c07e8e790c3e46041b985d70cc2134c12491b911f2032c434804b024539ae6a88e4788261a2c4214db78826003c006800b1086195c34c81bb036228446db89a91cf225b44b88c1d120603f43ce8029001e0034005802d06e608fc72389f919c60e1414a89850e92393638084a71411391e12491c69b6f00ac0148387028535468fd91ee942b092467946b987920eaa2bcc76d139510ee1f8907886a7003c006800b100e27c491289bf137a32a45e68a151f560dc407a835313a636dc4eb85f11ba628c435c843b0c9248a450689a9023216da21dc00f001a002c91289bd179a3eac1b889f1142a0d4c4e980f5100e36dc4eb85f11ba628c435c819b093a15e41b78c9f138a365c21d801d143229dc8f38117023a473c3cf8a210982403c50446b9942a003c006800b244a26f45e68fab06e203d44038db713ae17ac4e38983193e10ec00e86b913ea48a43018a19141229dc2c18e471cd529de3d28d508d732854007800d001648944de8bcd1f560dc407a88071b6e275c2f585f1093a0d4c4e991cb138a365c4df8ca9022e1ae432485fb141a20bc5048a7702363a1c27046b9942a003c006800b0d7248944de8bcd1f560dc407a88071b6e275c2f585f1138e260c21d801d1432473c3cf8a210982282431085831c9a1aca8e7c00f001a002c35c9225137a2f347d5837101ea28544038db713ae17c424e85eb193e271460e883b1c9a1c0491186209cd72854007800d001648944de8bcd1f560dc407a88071b6e275c2f589c51eae476421d801d13de27a44fa81071fee48a4301889d1432282443b85831e5e1faa6dbc579001a003c005835313a6472c91289bd179a3eac1b880f506de285464f843b003a041407e89f51b6e47e451891cf1cd6479e4fa800d001e002c4e989ef13d200ac01481c1117a050c122838313f1473e3d28671107539ae50a800d001e002c1a989d323961ae44e79225137a2f347d5837101fa27d46db91f9146203d44e389831cd6283473d91cf1386479c50c86630d5d47e69158842a3cf00ac01481e50c2605128e7c805005e00b423e923c9cd7003c006800b244a271c4c1843b003a201c71d86490c1a39aa2bcd225137e32a42bc817d02fe473c53b4e6ba3f2286253bc5b7141915e6006800f00160d4c4e991cb244a26f45e68fab06e203d41b78a15138e344c4df8d25100e15e48e78a0d1cd60d2c4fe8a7706ee0de44ba89a90492288407e89d70be2049c2608045141139ae06c80d51cd5473e007800d001648944e38983087600744038e3b0c9218fc50c896f0d5e1ad432c858313ae17d44e14579801e00340059225138e260c4df8ca908760074403817b0b6e275471d86490c7e28644b781cd13ea18342fc923514110d4e9128fab139221944df8ca9239e28643248a0d0af2491c1a951dd886605f42174579a44a473c50c8649141a26fc68e8805005e00b491e8e2b001e0034005843b003a2014017802d0ee21dcc8ee4353801e0034005843b003a1ae44e79225138a3d5c4de8bcd0af2486450a8fab06e2473c50c922d247e0dbc11f89ef13d200a400f802d10b2380c44e88f9249a0c3c18e89f9051e479c7a7877124a228c4421882f073a0d4c1a15251942a28648f3800f001a002c35c89cf244a26f45e68fab06e248b43248a0d193e476441d88270ce225cc0838339249f37cc4dd51e7801e0034005843b003a1e743d291e6a49b15e47d5800f001a002c91289c910ca27147ab843b003a1fb4777842ea4330c5417b87ea8af3003c006800b239e28643248a0d084648944de8bcd1f560dbc4e28f57137e32a421d801d100a00bc01685792472490c3b88a090df248622bcca15001e) (q (ReplayFast.packedGroup 6 0x2c2e686c10c2a47b41c489751ab228c48da91510dce27d4360800b0b9a185401580291f621aec0a251b58b7a28141a9806b001e003400583eb07da210c42089730d121a2c33f91b4a41b0acc20a83b2a2a31854037883f10861e7418582bb144234c43e7900d012e16640ee86c49ab3003c006800b1ab143960a288bb822a3ec40dc88428d83454450686a70dce27d42de8a05001e003400589cf241a184c5048813137e26f44e48d25179a219483a92250d820fd4797843303aa22e445d886d21c948961fb810506e11b062de800f001a002c4e786e713ea48343098813137a35cc4e28d9714120d144f789e9005600a4912886b176a128c2e885d70a9e03d4271804704ca0e343608142a19327bc4f4801f042b085486452258b7a28148a88a0d001e003400589cf0dce27d49068613102626fc6929075137a35cc4e28d97141227bc4f4801f21ca21a443688f9094617442eb854f0206137423c846f10ea21341e0820f069141d61e19074a1cb204c4df8ca913de007c87283c12449439640989bf138a34946cb834b069203444f789e9003e48a4426820b041e011c872522988de16d2868c9e9003e0dac0f890d0a44b2f7423c85b48ce319c425185d0a1cb2f7492590e4a41b4544007800b0b9a483431d85b0a43307040a2520d868a16f437389f50b9a47b41c6800f001a002c4e7826522a228342e686e713ea27bc4f4802b0052007c0058811137e26f44e48ca91a4a2f346b98865241a051407a8115240646041b985d50bae065c1da855706960d2444080d103e2233c8dc8252a41b16f4502800f001a002c0e08e0b241a25ca705c3ed1c15483637389f503ba07042de8a0506a601b4035800d001648341da843107d60fe4518863b02de0ecc90c9223908a0c1404b87cb057148663448097060a2102906c6e713ea07740e09151141a16f4502835300d6002c90c843106e20dbc92384330782040c0828f2f244648342de835300d6002c20f8303240a0ec2911c35313de27a4036806b001e003400f800b0c7605bc1d683b1082a025c15c8549177242ac1278984a4330d4c035800b07d648361d692058c7605ba901c5cd0b7a28141a9800f001a002c07a811503660dc40dc83ed23df0eb44b951518b6645428f6c02b0052002c0a3814b238f06b408a517f8e66207a868d17f10991b9e005800d001e1b9c4e790d11be62832868d0d10c9228628bcc563012d4346007800d00161b9c4e783450b7a045c1c78a05005200b40e88811137a271c4e48bcd1a262194868836f086608fc187828f12ea0c7413582491452049c51080d713aa18fc4b78e710cae19747b18a30a1a3002c006800f0dce273c2de8a0507d60fe451884d91ce13a4e33090d08dcf1b9c50c81170b7a28144f8806b001e0034037800b1d26275c8e58a0d238e45e451890a712e619542d3868f107e210c20b8c3f022217c28bcc00b001e003474989d723da180450491c70dce28648e58a0d01ae16f450281d122f241f407c80f7076a0f041e1882f23de481451451ef8b061ad42de8a0513de27a400f897f12f6261c69a88f111fa327c432834d06de29dc21981f1062a42aa8f6c00b001e003474989d70dce28648e58a0d01ae16f450281d1022e0d14656881d103228741c587450e920074504847d23d9471e2de8a0506a601ac007800d00160fac1f683f912e628c442088430d1e1a5c34c91b59fae025c18283b2a2f31b9c50c800b001e003474989d72396283406b85bd140a07441a9806b00de0484450889f1a4a2f341a58371076a0edc1f583f912e628c41d688430c561952749c5bd140a1b9c50c81d1001e003400580fd22f2275431f896f0cb23a4a8bcc0fd0b7a28140e880d7024242164509081995237ea6d3c3c1231d1b9e8a88e7f0dce28448a880d701fa16f450291b50b6d32b640e88190e7e0e2a373c5fd022e16f41a29151103a206406b838b0e7e1d2450e8a0908fa32b22dec00f001a002c2de8a310dce356631d920a996737ec3368e6e8dcf32cc005800d001e35645168da5005a3e5c4dd85bd146200bc0158a19210245e44d486e70b96167c6d38a108dcf28643b8835300d6003c006806f0016283432a80d723de275c2d3881d103220241c286e712ea287410c8de50699420650c8da5001a002c007802d1f2e26ec1a9806b00de471c4eb90850bee180450686551412035c2d388092406206c1c28975210237a606b8de8a4071dc43738a1d08fa37da8e3c3cf001a002c007802d1f2e26ec6d389f5070e183c30b8a0d238e28226d3c00f001a002c8f78da6a3f7048c7128372a3f309245d8c4a7176147be3318c0ea3b31d0c4114d5999660d4c015802d1ab227f41e48366a10f09743904d5999663564007800d001625d48ec8a1d210200bc0169086a3b30f3c7419220a0ab101c07c8370a01f39cc2eb477b8ef600bc016873b0df535662de8a31001e00340058d591352002c006800f1be6369e90689d49b2b0f14487c859121d3566407800f001a002c1c18d95003a16f4518900f143232cc1e7880b06a627bc036806b005600a400f802d138a26f44e38f57183a2f346b9898323b2050c0a381c103b63564187844106460eb41d582b9012e31bc0b785490a3e369c14a9055130a1d2c3cf8d430e02180c5088663095a479e61185d4a0ab1cd436787c71412) (ReplayFast.packedGroup 6 0x2f341b8810306de16cc91289c7130635cc4f789e9001e003400f800b10de0f0431f896f0cb241142e88bdd10ea128c24f8bb504962142437c2bb142216f4502812f143220444de8bcd06e2040c91289c910ca27146cb89bf1a4a1b9c4f789e9069621bc21744b5857628440978a190dce27d42de8a0513de27a4007800d00160fb41db84b513aa231c307860d139e282440891cd137e27144de89c9039e07246928d97179a21941a4834b06de0dc421780ad04ce21be79780dd111a224c47c886f1273011c86f48c7857604bc37389f50b7a01ac015802900162f8c87244b5801e003400586e713ea0aec25a91ed118e28b41c489750b7a0d14036806b072a0fa450283b707da20bc40c877123ca007418e8a3f0f0e41e2463c5bd068a01b4035839507d228141db83ed0576284437389f5005600a440891cd137a07045e69203028912d62de806b072a28141db86e713ea003c006800b096a204451686171412231c47d8ca91a4a41d41a4834b01a247041c489750b6a11e423790c8918f1b9c4fa85bd140a12d44088a2d0c2e28241db83ed072a01ac017800f001a002c016836f2382205c1c48975049228846de8e5d143912d62de8a0507da0aec50886e713ea26fc4e289bd195234946cb8bcd244a0dbc25a8617141216f450283b7069207c41a580d120ea04bc50c82bb142201ac1ca86e713ea27bc4f4800f001a007c00591c1071225d4820824504d2437c85544b58b7a28141db89bf1a4a0d2415d8a1107da26f45e6836f03e208fc9129075139221946b9812f143216cc4f789e90052003c006801f001600b44e78619085e0c3c1628f2f04ce426c4fc86610526174439a84af13090aee37389f50b7a2814007800d001624e430289cf1022272443282bb14020fb41db88271c1628c40e091b485771b9c4fa812f057638ec035806f096a05a432a44b58b7a281437389f5025e0aec0868e3b141a003c006800b127218144e78a19102226fc6929075139221944e38983137a2f344e28d971952180c50481970b9a0d14015802919de0fac0d7837106de050c1c682652132231c1e084b499df0aec2de8a0506a60eb41da8d4507f233bc5184d458dce27d4007800d001624e430289cf1022272443289bd179a27c41b881c1118d24e62de86e713ea04bc15d810d00d600ac0148145238606bc49c8fc493e316f45028353001e003400584311c160ed48f749398b7a1b9c4fa812f05760434005800f001a01ac014802b028a470c8bc46c18bf2438215dc6e713ea003c006800b057638ec4ea42bb8b7a28143608a3107f204bc03581eb0dce27d41a9802b0052003c006800b104a25bc4e585a7127218144048c99216205143678a1d071203d44c2897506e2086447d82bb1a3a1e7c6278a291cd2270a49cc5bd140a1b0451883f9025e286403581eb0b9a1b9c4fa8345005600a4007800d0016273c84c8e77102203644df89c5137a271c4e48ca91b2e2f344c1886506e20dbc46380f5078205140a189390c060e342158a0904ca1abc33484b48d83002c007800d0d821a3c4b78697012e01ac7eb8353105225cc9068a248d831b9c4fa8e3b0b7a04bc03581eb13e201bc90583b50d8235145168605107e210c61f8da90ca935162de8a0507860f0437389f51c7628342e6812f14320d140158029001e0034005802d101624e4408830f085626f45e6837106de03d411f81450286180c1c68a0904ca0a4c911896f0b4e3512914d13b008d488e40889c7130627146cb89bf19524264357865f0969351607a8811137a2f3479789c71306271460e835313de27a4007800d003e002c40485f10e16127426689850a9230a41278701213600740d38d449c7717e471d4939901617340978a190dce27d42de8a05068a00ac0148811137e27144de89c7139232a46cb8bcd130621941b8836f086603d40e481450286180c1c68a0904ca426425ac9ef13d2007c0838899113a2f7443789390afa411423c9097008e213426f824f0aae12d2905c5bd025e01ac0f58c0b2369477e2ab8700a36b04bc37389f50b7a00ac014800f001a002c8da837101ea051430289cf1022272443288c6a36b2814007800d001623f4481891b139210bc90e8a05001e0034005860504c242c400e838923bd231e0978a190b7a281421881c9085e173437389f5068a00ac014800f001a002c07a81450286181430185f9071a273c5048a0d04ca204484c89bf137a041c6928bcd11320d241b788c7058a07c479f821ea2a31f3c91846c18b7a28141a9806d001e003400583eb07da25cc91183aa825f002c007800d0d82275c0978a3122a219ec9055179a2f217aa8a8c5bd140a04bc51883f90dce27d4005800f001a1b044eb85ff22a203d41b888ff120630744e491b50bce12749148985243a003c006800b103a0e247178974a4530d4c4088a2d10321c2c40451b5825e28c4005800f001a1b044eb91798b4e482a8a8c12f14621b9c4fa800b001e003436089d70bfe236490548cf919e094a781c8651c153566185841e825f1b9c4fa800b001e003436089d70bfe1a1441f8843236a0c2c6ac89cf1e064544097810d22f21b128a8c5ff13e200ac01481450bde077461f4f038dce27d4005800f001a1b044eb85ff005600a478181469ab3003c006800b189a0e248a889748d831b9c4fa800f001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284404b8a3107f22864331806d001e0034005806f06620e2414689cf102226f464f8bcd1ae620ec1b785d10f3a1bfc24e89cb144221be367871a80df12d40d786e713ea00a401581b9028a050c0cb80930b7a281409782bb1422025c51883f91432198c4f789e9001e003400f800b02ba282424f860f071228344ba806f0f3a20ec4ef89e311e223f46bb898310c641d41b78671208a091470d44b58b7a04bc15d80970dce27d4035802b0052002c0f58115083e35640a28143012a0bf4183806f82ba01bc504449f941216f4502809714620fe415d812f093d057615d8a11025e286404b8a310cc616f450283f90dce27d41a28029001e0034005802d0c2e273c1c68811052626f439a8c9f179a35cc4c2883b06de1bfc2e8406f8b7a281404b8a3107f20aec09786e713ea003c03784d30996165c0ae89f90712127e24f861882bb16f4502809714620fe415d8a11068a003c006800b04ca0e3440b871f0ffe261400e84a704921e7c7144097857628440978a190dce27d42de8a05005600a4007800d001612d44b9815d10de22ec47f89011eae249446388bf082a105c04b8115028a050c30b8389102e28244ba825d1b4e20fc32b856b1bea3eaa6d3c00f001a002c3ce91c9003a2f8e18e911c918f057437389f50c1e231a45fcbe3025e22fc4214be39176240449285bd025e002c007800d02ba21bc15d8a110dce27d40158029022a051430b8a091082210c8a886571cd922ee2de812f0016003c00684b512e6057443786e713ea00ac01488bb028a050c307838912ea01ac0378be307d6105420b865506de025c3498249107e1f3c5104be39082210c2b791fd117f01ac03786950ca922ee00582bb117521be0358be282bb002c007800d057628440978a190dce27d40158029139e20444e3898310de05744ea88bf028a07047e286ae917f21bc005800f001a273c15d8811137a2f344e488651a8a0fac7d8884282bb002c007800d096a16f4502812f1432273c15d8a11102226f45e689c910ca21bc6a288bf1ae626fc6928ca913de27a400f90751d260dcc2ea85d702ba436c2db80d10b6a434423c8da706913a4e15d8a110016003c00684b512e604bc50c89cf102226f45e689c910ca21bc6a289c713061b9c4fa802b005203d41b581451d2649226a2c12f0dce27d42de806b005600a41b880f51a8a051245fc6e713ea16f4502802b00520fd47979181086603d490c486f857628440978a19001e003400589cf0b7a281440889c7130626f46b98bcd0dce27d41a2886f141a22fc132838d1fae42c41fa824506dd42c62de8a05057628440978a19102226fc692886320ea26f45e69225138e260c654800b001e003425a897313de27a400f8bb521362f74120924b06de0dcc74986aa9faf00ac01486611af247c42ea48bf857604bc43786191422003c006800b139e16f45028811138e260c4de8d73179a27e445f83f506de09449218a211fae195c7b148bf93f216f450282bb142204bc50c800f001a002c4e78811137e34944378a0d20ea18644de8bcd244a272443289c7130635cc25a897306a601b4014802d117e0dc41b78103047e41e485881f1049e0d2451083b50e6a0a4c7eb86571ec6276419a841507553f5e2e8849d1fad42c640889bd1ae627bc4f4801f213619842e891b91c3f12a470f8252a0f30f041a48f2b858a10ba45fc2bb025e21bc30c84d30b7a28145088a19001e003400589cf102226fc6928a0d20ea26f45e69225138e260c6b984b512e627bc4f4815d02060dac74985d1093a3f5c4c284af176a216c456892902b2003c006800b139e20444df89bd1ae6174425684af124e32a441888bf0c4a3cac2da4fd7943200bc01487350a0215cc3554ea584b21c7a749c3eb1022271460e835300da003c006800b0cae19642e7896f0e0a288442391510fa21f140b482b9076505762de8a05057628440978a19102226fc6929075137a2f3491289c91ae632a44f789e9003e0dcc2ea85d70cb2436c33088ad1102057463189390b6a114c5dd84b29273034443d486f8b7a281415d8a11025e2864007800d0016273c40889bd179a48946b986e713ea27bc4f4860d1412127c1fa886f1272000c08183730baa175c33084a7119e220249cc811139221944e38983138a365c4df8d2513de27a4749886b12722ed2749c5b313de27a444790791d263a947eb5079839e109c06e834a9faf223c2d989ef001e003400f800b1fae03741a583c117ba18fc2be896f0cb21aca7ebc05d078610d449b832090df16f4502800b001e003424f83f5057628440978a19139e20444de8bcd244a271c4c18d730dce27d41a289ef13d200ac0148265071a21bc86d8bb509463a4c8f885d890df0d142de8265071a002c007800d093e0fac2d982bb142204bc50c89cf140a20444e38983111e3f5c4378fc522613f5e005800f001a0aec508812f1432273c40889bd1ae617547e2c6590c7e25ba437c2bb142204bc2de8811137e3494005800f001a12d44b986e713ea0d4c035802b005203d4081814301ba07ac0d5834b076a0eb224fc12f1432003c006800b139e16f45028811139221944de8bcd0dce27d41a2806b005600a41b880f510de127c132838d028635160e081eb035e33be0d589f090df0f0c0e791cc893f0aec50885bd140a04bc50c8811137a) (ReplayFast.packedGroup 6 0xac0168a0111ce11ec29784e504d627e41b2837d135204741b848e7801e0034005806d139e24dc50085bd140a097c40889c910ca10c421789c51b2e27c447389d49403003c006800b00da273c40889bd179a097c1b748e793de007c5048bdd11ce0d4c015802d00d627f41b2828d00da01bc2de8a0505d60c8413283930c1228040e48a18941301bc2de8a05039e072c50c860913e928061a9802b005a01ac4fe8365051a01b42de89ef13d2007c7018bdd11f222e4473832104ca09ac1c981171c76075486f8a1093e3003c006800b00da3cfc4e749b59952306249bc06b13fa0d4c015802d2379247e35a854f0b0d23660568bd2851b01bc007800d001601b44e785bd140a20541468a1900d627f412f89bd179a0dc41a9802b005a0d941b383b513922194217831d13f20df44d480fd13ae17cc50684310232003c006800b00da39dc4e7428d801e0034005806d139e16f4502825f00d627f40158029005a20444de89c9179a219414683b5085e10c4187831d038207444fc89f506fa050c14780f5047e0dd212fc00f001a002c2de8a0500d6097c4fe48c78d6a127e3f1843480db01ac4fe85bd140a003c006800b00da097e1f6825f12e501b6007800d001601b400e806b13fa0d4c015802d06ca0e044d48367076a01bc2de8a05093e275c2fe86011432282425ac1d10b0610c477f891e893f16f4502800f001a002c03589fd06a600ac016836506fe25d4036801d063a0e044d48367076a03f451b837080db01b4518806b13fa0d4c015802d06ce0f548eb406d86a616f4502806d001e0034005849f07d60fb44b988411d9a210c8e487b5057206dc1d9449f801e002c006849f04c2275a24fc00f0016003425a898500d627f41a9802b005a0d941c089a906fe25d403785bd140a127c50c86112376282224fc00f0016003425a898500d627f41a9802b005a0d941bf897504920e044d480fd06ea23f424f44b5801e002c006806b13fa0d4c015802d06ca0e044d4806f102e00bc6de87bb143a098450880fd057612d450c86070c222834504847d10de0dd411f871f099622ee344883e90df23ec373cca90b6912d61a9802b005a01ac4fe836504c22844007800b001a0e044d480fd05763c1424fc91b06ce0ed42de8d5314090aee1f58cde851b01ac4fe8353005600b41b3425f86a600ac0168096825f26a407e837480df01ac4fe85bd140a0d4c015800f001a002c016806f07da25cc04bc3d506cd01be03589fd0b7a28141a9802b001e0034005802d012e23ec47f88fd120632a460e891b13922044516836506ce0dfc1c083b512ea26a4218842f06220c7418b81c5039628a40378d31130a057450e870504be04bc4ea425f93de27a400f87050e0615645da8fed17b9057639b8818825f003c005800d1a6226148e58a11094e20643a189c2812f003c006800b012e246c683921d012e0dbc11f837101ea01ac4fe85bd140a0d4c015800f001a002c016836506fe0e044ba89a9049203f451089d718b2282409788d912de01ac4fe8353005600b41b383d523d104be48f8983001e00340058a1903a234c449b801c812f0dc407a806b13fa16f45028353005600a4007800d001600b41b383b5086207040a289a901fa07444eb8a1907aa2804007800d0016236430f406f80d627f42de8a0506a600ac007800d001600b41b2836706fe0ed44ba842f04920c745108d31145101ae0ae86e713ea00a401582bb142216f4502809714620fe4035837101ea05140e0812f1432198c4908d4480d7057403782bb142204bc50c80971462198c2de8a0507f21b9c4fa806b005600a448088fd124a246c2ea80f504be05120aec2bb142204bc50c80971462198c2de8a0507f21b9c4fa89ef13d200ac014801f02ba0a344088a2d0c1e185c5068a09093e23ec48088fd1952349449289831236277c92385d50ce2411483c883b01ea04145ee8143176a07046c4449f825e1b9c4fa85bd140a057404b8a3100de0fe4035802b00520dc407a8143038207ac0d5849f13ca21944f8449f8b7a04bc035815d00561b9c4fa802905762844502809714620fe41b880f5028607ac0d581c102060dbc9128a19051a20445168617141201bc331835313de27a4007800d003e002c413883b12e60bdc1d689f1076a246c4788d77069219c42e881f1239d0a3603785bd140a025c51883f9025e1b9c4fa806b005600a44de89c9179a21941b880f50286097e0e08cef03d5057615d8a11025e286404b8a310cc616f450283f9068a003c006800b04be12d44e7838d102226f464f8bcd1ae620ec1b7879d0ba2127c4e5849d0dfe0574510828d10dd12d612f82bb142204bc50c80971462198c2de8a0507f21b9c4fa802f001e0034005802d0c1e185c1c48817141a28244ba84b506de09245108dbd143a11f410c88bb0f3a20ec4ef88bf92821b8a45dc7190d9e289225ac90111fa24944ef8df50ba220ec510849d0f3a1c7a12fc2bb142204bc50c80971462198c2de8a0507f21b9c4fa800f001a002c11f836f120223f4481892513be272441d88110f3a28b42e889cb0712205c24e8d2304bd01be2de8a05012e28c41fc86e713ea00ac014800f001a002c25a8091037206bc0a1806f047e09741b78389120626d44e7406f896a06bc37389f5005200ac0dc8143012216f4502812f0576)) (q (ReplayFast.packedGroup 6 0x1c8c5578c7d151e3c642db8a929e7710143d3883a9d8b35cc3384e41920a2a9c762829d1e7609ac40889bf19523902901c63f23f93906379846d01ea029405190e3152616e406481451c81438e31f81fa84d7021c0428089101a26f46b9826b1e22400c31d8a9e9e3307ec31c8f19153d31f663e829c9e1b05240a580b5022931f64828aa70152028c3938c7d0a0e3c5c5494905946602a4051809913da480c40689bf138a26f46548c1d193e35cc14e920b151e3c3454985d50ba2127425684af120a141423687410e7216e453f8aaf21a61e7c41d81a521c5482e6b98df49e1b1bf42e68f0d0e72124455789050f3e2f22901c663153e021404380890cda18ec80151fd904a400a8f8c5052356141a772c0a7014a3b928f7c32f0ff1379610c8de51fd13dd61ea8f74a3db064c6e691e9803203ba8f2c2b50ed9472e1b283610322472a8f1c33906c20f4e1e883d300ed475e19d86cd06ca0d8437a86f7032215148e5c2e300ed472642d89aaa3871f3442351c185660eac1858768a37b0dfc1c0804ea3770c744078c930fcd46de36686f8a36b151c0ca8076a307060c0b7517b8c9e373c68d917987ae20ba8a8c2590e31453e2098842a1df1f442088840a1cb0cbc40050e1804e009437250df81b244c468085b6a1b729ec0098015002226a2868c58114494326836836f06e2092407e8acca1632b5c5818b0715ea3ffc579506d982a2d9a823c4f91b9940d61498817051d402618d8e1a98a3114c2e8400b80163142803c00b236d3f5e005917a99cf002c673478580161e125f7c00b17dd3f3e00590089b0b002c6c24dbf801636fa7e3c00b200d36e60058db89f8b002c8364fb7801640d213cc00b04f13bae0058eea811b002c0464fb180163eda7d5c00b1f9d022e005808a807b002c01e408f8016023a01fc00b007d3e2e0058fc68083002c0204a73801629ca43ec00b10f93a460058e909cb7002c72d479180161e426e7c00b1b9d311e0058c469bbf002c6ef4dd18016374268dc00b1a3537860058de09b83002c6e04dd78016375a65cc00b197136ee0058dba97d7002c5f54077801601da5f4c00b17d12f1e0058bc697f7002c5fd4171900e05c431b4f25832a06241d74f05a3c616da6c4c53b0a4915e6005857912ae20b43298d889dff18340a24e938a6e148a1d0c2d5074139b616d83348af320bc005808f0ca218fc29189571cb6201416a85789c77064c32a85c90b8e13fa714c2d3056d33be0058cee9b4f39dc4ea4d8997de272a691c3df1a4620ba6a2c18f03d134a62a791829a47187c4e54c598d9e1f14390461f98b2273c40a800b0c3e1e0c4bb8957178e0f9c3c4878b0efa010401d808f137e32a43298dcf0326275424c859b06c60d9c11b82890b6a140423e89c28c3f0ce430f4cef8f3a1e7c53989848c3f002c4b989570f162fac30f4c598016255c5e383e70f061e2c5f5819312de28dc19c8bd1905225ca51bc36306ce0dfc11b4a318cc63c92516c00b229d28a633983fd1075289633186aa944311fc23b8bd08e371b3c3d9871a943328345048a11143128762eb85570ba9282637089eb141128668238bb504da0b245ee4a11848e427c38140fb81f617540cf8120941b085c504c20d17a5281607e812094031d0c4fa49fd8c2240324fcc6cf0f9232c24fac611103127c61e0821b06a127be25389e98cb2174249bc6910bd5239e26685f08ef73e2c27f45bd862e085c136435388e21b8a146c5730a0109ae33685d484bf074409041c5876a354a097c6590ba901be2b7876680db1f2c349884680d70bf419a402f885e00b64328964805721743f5400f85e6003a00fc1f10691003e175842e801b1b24877400b851a28a400f8a1d00161dec4fc400b801e002c006802b130a097c03690e9139d00ae00f8a1d051a28a4017802d0e4636f2014cea30bad007e007800d001601b44e7828d1452097c03589fd0b7a2814014802d102226f44e48bcd10ca24dc2178431061e09ac4e18a091422007c3a388e7053208fc1be812e803f16f4502825f001e0034005806d139e01bc40889c910ca24dc218826b1386282450889bd179a280421783530592271c4c18d73137e32a44f789e9003e25d40158311141a27c40e289f50c2628640e48a21110221d4330852f0d552886007800d001601b44e78811137e32a44de8bcd1ae616f4502825f1392219449b843106a610bc164826b138628045048a1112ea0c440158a0d13e207144e28ced00d627a400f886d1122012406d85b90dba11dc137824110a1071612f85bd140a27bc4f4801f01fa071473c83750bae155c12090aa941301bc2de8a05001e003400586030bf626a40e88a189403097c007800d001601bc1b880f7020627d430189d693e3003c006800b00da273c40889c910ca26fc654825f0b7a491c5024353801e002c006826b138616f4502825f00da273c40889c910ca24dc217830f137e34741468a29140208fc473897504ce1b82015c06d00de01ac4fe85bd06a600ac016860d1a51239e014802d0e8e0a4a135c00f001a002c03689cf102226fc68e826b13e238dc47349f1801e0034005806d139e24dc13585bd140a097c40889c910ca10bc4df8d1d058a1b82135c5bd140a097c007800d001601b44e788111392219449b842f059210c44de8bcd138a365c03589fd06a6) (ReplayFast.packedGroup 6 0x1344557c5030a0a14f424c4aab85fa0a5a553c1b9187d2a8e10c8dee953f013414c4a97809a0a5a549c309010b01940424a8f8f9a2e52545d00b1fe128360128a0c944300945104a87807246e245ec09d117929fe4028f9894f7287c8264a338f1e39d24f6c56f1f99255e0508d28928b00e48c247658da63f42389c6d723c91bbe18090a887431594934429d84060e82135c1f91c5107ee05e9188823f1b3c8c340a780ca004c0088015130902960328013002200544e940a39b56022204cc0650f9e3114043871c811301940088015002629ca043c06519ad02160098fc480cb1bbc0324069846a1be2033c8a912c901960fd8065151e0a74551806914fe1d040338a9319360262033ca8b00d229fc14e8aa300ca2a3c3a08089010e02140338a831cca029c0518811137e26f46548bcd014a082414c86f7070611b47078a7a814b34940448087010a019c5418065151e029c052811f069a0d2453d80c9076a0e0c7d28f070889047e6928089010e02140338ebd150502660328a8f053a2a8c7328d4c80d301a464d829d154639944a286f280d30224043826500ca2a3c14e8aa30e721c9c0348ab70fae1c4c14e8aa300ca2a3c0338e6504d62aac27c811f14dd01a6034829d154601945478089010e02140338a830e4e2a9c7118a9f101e26f46b98bcd137e3494132880b151628cc05380a5014602644f6839104920dcc1b780f507d606946ff844b150e0ed482083ff198a0d2c10580c9015a051477f860315262a5c06c909b237202a633085d080d32a2c14e8aa300ca2a3c3938aa7101e26f45e680a7014a09241b783eb0899019e3778a8b18ba0a745518065151e2acc0548739155e1d948718a971b8a1e743778a8b01522acc14e8aa300ca2a3c40a89bd12ae1c9c5538aab1cca047c3b48bcd0e8229fc124806706f23852033c29d154601945478e65010e019c77282b7040608ac03486f909f231f26e2c0a915660a745518065151e1c9c5538741142a29fa4abc29d1546019454787270e721d0453f8ab3154e2abc55b879f142902a655992a50dde2a2c0328a8f1c4602a405380a50146251428383df21c618741bc844e928b11b492b475788060dba377c6ef21c62a4a377c945053a2a8c73286ef0eae3c5c55949458eae2acc14e8aa300ca2a3c73287410e721c9c40a8a7f155e2a9c4df89c5063a09246548ced04da326c10486f908da12449244069802e08ac623406580d20194236829d1546371492b8ab280d3438c03443a9894e251426e4171867e2022034caab010a021c0448e23153e01942368aaf0b06255c55b8a93193601a4269849508b64aac801845d00363994033876d056e20241d48170a557197481986aa92af07ec5578e23153e326c5558957154e160c032846d101a27146cb84dd094e1c4a4abc06509a639940438067011201a43e28bb30ece1da424a85230b42255c5dc4e1d839238724abc20312ae0d0415b4d3b9a762892954c59f1011495e87188111b0e2a4a78cc04504e50196032829d15463994377cc9b0de5019603281fb8eae2aca032ce23254a2a5c269829d1546202c03287290e462abc0fd86ef1556495c55b826b1e32186292bc29d154639940438067011201a43e287690ece290c0fc82b70672495c64c41fb853a2a8c73281fa9937047c5554065853a2a8c732806503f72aac37c811f853a1e0c55140659c462a7c9528a97154e129c64d8aaf0b060a74551880b09a61d4c118880d138a365c27186ef041202240438085150620344e38983137e3494405834d1c462a7c0fd863f0d6a019408f8a7a99374a9454b8aa7094e0a74551873b14fe20541248c9aa54f005c07652a58b9a1c4a951c9031d354a8600c816c80cb0a745518e231cca1bcc37c8741051218640324dff879e37fa94fc0e9253b0df41b2529b8682202270ace1514f50806100825ca533097494bc20110114a560fb825c998f08fc663490f83f208da1e3c90f078d34be69784fea52712ac3804ee5881e3b92948c0c906d14a3e15a8768a51b03a41b34c8f8b4e323a945c87911694a261be860d01d235b2943c431086a0bb419052858f6a4a0e2078840a503006c12e4e9b9d3621028e4c1f10dc11ec68e487b0a4ff14c46ca527d8412309a666cccd06e549ee02281d1063a160c359897f1302235c78a8f5704e641a436e8e3ca4f311fc73d527785920b3c21a52758a5e1ad2939c2c7064149c64358048a4df1dd4701526d84921c0c4cf890323e549ae14c829703ee08ea934c4610999499e2d58808853b1b6c14e497b92f61aca5fbc77117ed499617a8bb480cb029405180650296052405a80f0a0130c548044bfd97fa24f2931c41f03fe0eca33bc85b12f219da861c55b2185498611583669adf01146b7525f8a9e156c3f24ee79dce10ba92ec31d0869496e390871704fe1d5292cc3f91835495e23385230b5e255a92ac47d192d3996732829c88cb11942665253859210ba928c23f052549361f58d52a49316d45495243a27a2f6291fc16b076148f60bd914ba296161a4aac9550b0d48d66b989e8a463117c24c522d8b0611f43f2919b0dbd48ae5e6836e9bff029c0528dfea44734744b4521d9f420972720cd8b0e3131f605280a3010a3c32482c49d20bd09ae7208905154e0a7440a89bf195209ac07a80a3014a03f453d81450192))) (q (q (ReplayFast.packedGroup 6 0x138a212c24904321b8c4c4899318a62f3446e88f70e061c141b78373142209b41a4834d0ab20694163842502fe23e44854e6f900a1c747d78e2d86120972325d1210bad13be03286470c9601da035c83b1d4e1c0a016c065255e00b43b88783105a2f1c3c581890326193c0358339255a33f41d8884f06ce1d6c18182b5041208dc51b837706fa13bc7168c2716f620945d34e2d97222cbc5b98b931c5a2b2a277c3eb109e1e0c3b884170c3e20fc6d5865709de1b845c88b2f1ce22b2a30fc0650022005430f44ef982e27144c48bcd10262db460d8ad280d7019403592af1fce2c8c016878316322f1c3298193105a151c3b884ef00361b5c19d8fb906ce3ce410481f9044636ac56c85230ede1b843ce87c513122c6c6298eb889df0194035802d178e193c58b877d255e4ac47f38b2309de1f344208411161a024404a883f0d3a195c3c592b307d6151c2cd865316221e0c58c8193105a1dc47e58b21146e20143b78de3254a304c5878e6f0c0246f427f4fcb901a34cc6138e71137a2c3c1048abd179a0d9c3018371100e0cf47c580f51ed113be032806b005a2f1c9578fe716461e0c58c81930f1620b43b884ef108220fc0de835d0ace3f2c51b836724fa2c82277c06500d600b45e386531622193c58b92af1fce2c8c3c18b19162a27fc542818f03261e2c41687710f3a1f2c3e2835d1636065c6098b0f09de2c4c34c8843082606e45868e6f256e2af495c8b21146e180440385eaa573203473d8e711cee271423b865b019a307489fcbbb0e0539be58c83691f5a082479e8c27164113be58d819713fe2a1432c8e6f037213ba737cb1b032e27fc5428843037613be2778abd256e3e947d644ef9e4212b42578e7912d225b46548c1d0b6e1c0c0668bba805b019403592af105e0f9480383d51cb614e47f38b11164600b42778fab0daa210c42089730cae15bc3e6801121f61a6406480df162616dc7378abc9f571db43b38305056d13be032802d00d620bc1ea92af1fce2c8c803853907ca396c36b876d0ece0c143e5835d10863ee434c8f38805b0194035882f07aa4abc7f38b2307ca373c58b8e5b1622401c29c852907be2c340ca83b500160fac95a8fab0f3a0c2c3e587c5107a4ac458d835d037206d4016801703de1b5c19d8fb90eda3ce413586f9163213bc52289ff150a16d42db847701920d9489f8abd256f0e041be8b21142a2b6289fc1d101aa03342188851123a21d47ab88d9863644fa277c95b1952314c4df87030e022034124849d16422b642f7837f0c0a311a016c3eb25661db440188050daa25cc06380c901be2af40e885b7005a10c21aec0650026004400a897280d7019495783951ff620a454c8a1314b213bc1da83df07ca401c0ca882d1656396c6e785290a722d445b8806b16f60d741f58fab25624ad43ce87c516ea20344e289bd139239ec60e8bcd10ca39dc218842f0e023aac1b881cf0636114c46c52b58ece4ad43b5435d9ff621044148ffb23fe2dd41ca879d0f6a1f343e592b1200620344df89c5137a271c73d8ca9183a35cc4c185b70e061c04229835d10853426636835f87da3cc21aec19714262a6432b86990d562d842bd90d3177501ae03292af072a3fec41484ef07ca065441683df1656401c29c8dcf16e2396c1da8fab256201ac42191ff1082195c2b78b750f9a400c34c8b611d5e0fb47ff8b3f1a122b8c7d48ac680d72cac1da839500d60d743b68767060a0a7437792b30f8a09ac00b8b751ffe2b8c1bf828f06ca207409f8c4686bb01941da83951006201436b86d50d9e25bc5ba92b30ed60c2c3e58011037206d413180c71ffe0d7c1ae80df15c6206c147874900a13eae03287b51f561dac42092b58dae4ace18182b689df019441492af17de193c5b8865316a20e54417877d2562064c0ba8c6f16e61e2c3b892b516f64acc1b48fad103608243a484ef12c54ace414837b07020dfc5958ac715c60fb418e9141123624644a08d3511fa1b9c37085b708ee11fc95952b5905229645098a99184e203473d8209137e27144de89c908ee11fc1b48d1d19523d5c5e688650b6e4acc571837706fa2cac56383ed247239c40e880cd06de0dc492f8e172392069c85552b39052296454c8ffb141a02b4066837106e62b1c1f583ed04920de48ff8b30a5632c7c4148b78a55f01943218645200e2fba956c06507aa2fbc0c983629f8f01947e352ab933a24943318df4a1f7201440181bb21f54a962b284610a4521ee00d851d057105465ee884d019e054443d4c678e6a319a934c341067e26ea92bc7d1108d388e0d98e22a4931c8c38c51e588fa13728dcc7270e31462625e85e6952f1d1c54b518798da3cc28c2c57b0fc9439e124824f043915fe2bf847b09b9438e701923911f142a60f286c4a09b013430e5041882610445414ff1865a113a7ebc10f011515762ae90e69fa3418c5794fcd83923f727e2c25705293e662fe85e6909311f44244f518f9a2c12439c47d10e53c1e29c85249dcb19643554e759632086456c4e6583721062714c637031205b2711c0bd02d92a9e0328843154e20fa70ac47d1ea137fe03280111fad37162ae85350b35097e06b825e9b571a5c694c7cb107d335e3e688409937129c23e858318fb44846fa4c5d86161f4a5fcc0fd01ae074460d8e2502412ade5fc8c1a9567) (ReplayFast.packedGroup 6 0x4f5e58c93d5904e2e4a9e9c45909954f461be8362a74735cc5a393a317294f3e3999086a79b004400e53cba0ea414a9e4c5ad0b5e023a9e3c015278b00444e553c3a76e2e829dac0b727694f062d685af01194efe18e8b2ea77b105420b8012a7772c84588916b15794ee618583030ed14ede4138b1ca76b06140b64d4796de2e6c6a38b4ca767325c5c65297a52e1c829d8cae916362cc488b8b02a75f051c0a4818b01e14eb68538b08a7572e0458d8b31160643fc56653a9963e2cd45838b85214e2b429d3d06316394e9627c84e90bcd4e8e6fa8b68a7432c149cfc21915d54e761bc91bea737325c5c9539986fe0d829c5d38b16c94e5e5c0866316cd4e565d28b6b0cc62e129c9c4a7168d4e465cb84a716914e3e5b68663170d4e363698808a717198c5bf538986c20d9c1be80eea70f13dc29e849499df33bc3cf811f13094e165dd836ea70706cc05e811488030ffc2008bb4a70308c41bb83689baf193c6eb537f838e1abc0d38124a6fb1a1c341934780264d1a9bdc32f0e5e0a5a9bcc3e50f2a20ba04bc339012d4c7e98f8366a6ef1214280853508d54c6e03b931726353f161118fc4a6eb150c98b537390120cec19e8040a6e31b1c38b87210e5209729b7c6cf0f8a34f29b6c6c70e524dae1128c2ea6d311b47a15367863a4d6a9b2d35d01d2150c72d900726c708b41b453618bce17ac264810d1bfd4d7e0e781d124514d7607486c09f9b3f34219535b9e9a38f20abc6c70e521c620aac15502ad4d666f18500a6af3bf463f86990d2e37fa973c6c725cd4d5603189a50ef14d4e0b480a6a6a30fac88b8b1aa69f1f0c42051898bea4622943c8eb250d03b62e58f8d01d94b4e39a87cf25a54d362638040a69700544e55349898e1c829a3c011002a27329a2c56f037a0c2c009431785960c5c13950bd839642f29a1c0cd14194d062d585a913994cfe3e487c71bfd4cf63ff87f705ba0cc299dc8c910e94ce62908faaa66f1f144e55335898e13240088040a6670054008801313ad4cc61dd8fdca65f23e4434804aa65b343c97e532b832603ba16cc297052a0b6419a53298da61b4401e4c47988e03bc03882369a2b011440a8d1502454c9e16c8332a64b157c26553238f9e1f446ff5321897a17ba98fc33d06762732902c547263e112c223818f070e01dc16b83af07563d4c0d5834124094c7e2a382dd00ee062479283ad05f20cfc199877d05710ade1c2844708920ca40c78076840b1dac3b38205056d454e9259152a63b104c420500fa01e203298cc82d26314c6e0738362a6330d8c0738d1aa62f0f741ed8076a62b0f5c403882f05ae4b6406283b0a62716b42d789849aff35fc6c086170e9d4c46217930f9a5a0d22986c5f71acd10261eb8408a5f7377c97d9308a617182c6865309905e4c1e3289006a06711f48198ee4a60b0b84981c5470f354c067088fdca5ff089437b52fd863a450297dc793200d408e38c90230e394be63b88e3ea5ef1f345b442b18562004a97ac73509954bce6128e06a5e3209c58952ef900e089c976c3e506cd4bae39087190e4e132a974c7d110812f9e2cf8be7162616844148b60a5cb209c5b752e1876206d40b743cd879a0f2c03b4be78b3e2f9c5b285a50b46275c97082291cb54b8697092e4a5cf1c9c05152e5900616fc37c52e387b20f5c03b52e18b3e1e0c5b44be78b3e16845b08be7104a2dba929d2df1bbd2f9e2cf92530b4a168c4eb85a110062f9c3b88b690ed21c4c3e58dd497cf494c4038be707564b7e1eb8e5a97cf494c40889bd179a167c2d285a313ae0fac4038803184e2f9c1b752538b3e16942d1925313ad3b5e1b08ed706cd494e15a8b689e570b3c92942cb85963caa96ec24123e54b6e0b78077036a0f5c15483aaa36b46d436a86d712e946d63b3876d060a1edc86b406580ca46d28dec0652379478e03291e2a2f701948bd51d780ca475a516c0651459002e032800aa00f01948034ce780ca339a3c2c0650f092fbe0328bee9f9f01947e74d8580ca36126dfc0651b7d36e60328db89f6f01947db427980ca09e2775c0651dd5004e032801280230194008401580ca00527f0c0651fc13a460328e908f2301943c84dcf80ca373a6efc0651bbd37460328dd09a37019468d4de180ca37826e0c0651b81375e0328dd69ba701946e94cb980ca32e26ddc0651b7531160328c44809f0194027405180ca014261fc065187d01de032807697d301945f44bc780ca2f1a5fdc06517f54b661d883ab036a2fb296bc349069a1b8c0bf853110e94b5610d86e1059e0d22969c4bf0e3d4b4603280850022005400980410e3d19063be876a8c7b0194320863d00ed053e43a814f1101061e0c3816ea59f0194803882f259b0b841b350d580ca005486a4be580ca1a4c34a8be4a597218c5ee4e5b80ca396a8e5c0650462467c37b854523954b265d283f916694b1e6298e2e8b331b1429f8598a58b01943428f93107e105c61f85e70bde4b0e2d5811087a701941e952c185c60b841b452bf81ce0de47d6514b8d5644c48a552bd80ca1cc428084fd0c2e013a95dc065178e1da295cc5e70be2180c0884beb80ca2faa95bc06507ae2faa86bc065002a435a959c6571d6d4ab62b4927d8b4e18dc64791218312388a7e5cea70bd6167c2d580ee9d4f02d408848ef837a23ba485c4a50aee)) (q (ReplayFast.packedGroup 6 0x539e2b787d4a7274e4c79054e596b62dac7288ad0a9c72e345a38aeb160a2d646f48ace864f0c9c22543a7874e2c62a70caf904322b7aa6fcb0516b22ccc5c1825f159d53761e983aaa9b70fe459b54d98ac215bc3fe4c2b98563b3aa6bcb9517422d1c5b48b8327da53569558ce8a9a73ae457354d196d239445674ef1900a18d47784f83867e3e0aa60c33f29814e8e40693a31379533e0b483b2a99b0ed4a6254cb8ad615bc39054c9867e530aa63cab514ea2e4c5788425161553165cf8b05171a4e7c66254c3811a023c04593e8a9830ad41d954bf86720f249ce54bd87f22ccaa5dc6e9101105061b3814106c152e60ff8720a96f1d9ca3087d6a96b21bca2154b3948a2a1458c8ad9084a2c6a7ddc0951f7552c63cf926c90df18fc43754af96462e6c5d28af11ffe2ce2a56ceb915ad52ae5998b951ffe2baa437c86f0e7a3732a54c86f0c7e20bc2a18dc917d60b7c3749126a94f2e2c5748b311fd22c0aa52c3ed1661528e4768bcd2939507e1b38361070203ba437d4430c7e37343a0872708da3704a0f8b2117322bbc5ae8b3710de5272a0fcdc10c7e507c73d8b5715be51a487454a1899a17baa4fce7b164d5276124898e9cd739ac4ad549b961e0fcc59254998ad61332a4bc80d191641a205ec0bd007926de63a89b6a92b418c58b549396360fcc598538fa71e2e9aa48c82716213dde0c18f7680df147c037548f962e198c589508da11a2cd2a46c35d2917209c9a3548988762ed2a43cb671cf22b327edcfdb16d152163f582c90fc94976598925d15d1520e6748b12a90332044fd547f84f61112a3ecc1d1c5d51ee1c68142a8f32c4c59483ed20d951de5ab8b4f1bea2cea624cb5718922b7aa3ac0d7197d51ce8058a9ca7774eec579533ba6760872a38c3ed16694efe9df8ae694e702243b28a72a8df040c543546d9cf22b52a35c0b5007951a61f68b26a8cf0fb45948e79157d51961c98a66a8c70ddc1b254618ece0c143b6545f904e2c62a2ed4590f3e516e4138b1ea8b3209c58d4fe38f9a3f8a77fceff028e0e0c0f5545781221f5aa2ac7cd054e1da2a29c167011551463e882590e41513e1168360a89b0cec9c6544b87f22c32a24c8271641511e2f680b51f1550f636b82b10ed14fbe36b82ab0ed9471e9ec86e294d72c3c5898df516351bc625685d08b8b052c53591c7028d1076008816c874f0fb45974239883a17142d6845b08be0e9c43882390de24fbc5f5943d2883369420f543d87ae5102a06ceb7164908e631f841d0b8a0e9c2d6887108be116ca06854309361d242d693ef17d636941eb841f288208e440453ef8b5a50f49f74c7998f2023aa22c0131395502e2d0930d281617b2a21c5430c7e126211cc3390471510618182fd05c950fe5ac8df3159d503620e85c5074e18fca0943a788be116c2d6876d27722ecc1d38637037a5032a1ec4150d260052a1dc2ad0ed94fbe9f78636a84339ec5af45c58c7e1712a05c68d1bfd21c60de8870a80720241a0833f1f1508e619f8238a7ff201436b940a9b531a3c6d453f386724fca2e2c41d0842372227dc1b91bfd10865f583d71b7d10762a193ff0dd21bc4a0193b909f650ec2e294210e4a1cfc39e912700a6168431c85c9084206e40d7841d286a05145d8d063162e2b645918b0f16362c4c55e82490cc62ec2a1dc01b1b0e27b40de8014a84313eca0193ff0dd24ee4a1085a10c5a37343b387270e7250043eb541988da506473d93e4a08f18a43b3856f0fad17162e29046a84313eca0193ff0dd24ee431f86e908da37343a08421286a508227dd40327fe1ba437885432872361c27d863f224d432658b8b1f15b22c3455e90c91a164bf2a1cc629107a1d9a27dc63b09f550764ea8e7b139d4fde1b08369067a03ba27dd4031b0e18fc27d4d878b5a4fda27dd40327fe1ba437885431b9a411c27d87270e821ce4a1c8d86a81339ec4ea4d87a77237041f5846d071a106473281af0292502448d8d8716222b7c5ad8b27222e2be26c3d40912364ea46c3881116425074577543987d650e4403862d28521db403b82d518dd50e64048fb9067a50de4c289cf21d225d2a1ac8091f720cf404553f7803214849fb543396762d4c75b8b5aa8632e245af8b0b1672481c56a5415837a1a34043801506161c82a01d3ff282a006c00c94030c4e50be374880900160d0aa16c68d002550ae19d833d1f15500ea0a80190b5a500aa14c193032a0d9aa00c0932801509e58980fd1579509698b9380a8470c2c41f54158c7e4ffc37886e9282950869f29063283f39ec588541d966e445c584541b887e1b12a0ccb11282f209c5af54158a86449ca09c46d28232e7ca07ce7b16b150362b7801493330aac00986d71331502e063808aa81323f4683880f15de30545cc5407a62e0d8a9ffc63f27fd50160a2838aa78b005400993c4a807116c9fb4871812606d44388636a7ff150c6e4923127fd500604a8420a7ff16b400d801927fb20bc9fdd0071cb14fe64c88c17196a271440685b516b94fde31b93f5831206d40b653f387a60d9a9f8c30b1fc64ad29f7c3a510114fb65ca879f17394fae2f885e70c0a07ea9f4c7d501114f9e29b845b09294f9659093e3904e2e9a836d06d15c1229645289f2a7c32c4c73c8abca7bf418c59153dd812a10629edc87108b6023a9ecce7515e5) (q (ReplayFast.packedGroup 6 0x2a44505802d15f25384a9a9221101e26fc68e8d250692218c37183c30a62414a9e5d1930fb620344df89c5138e34746548c1d1306353c7f694731d961aac9a9c7a9247b15343804ecb97d616dc35786ab057e48f2164d513148e1d449e582c928b21df45f582ad07ae2f5c91f89850dae0cfca7591c126a60ec2164c2c91d96209c56c4ecb8efa2fac15683d717ae48fc4ba86d7067e53ac8e083b102d2435a164c80f05923b2ca9acdbb164d3b2e1fc90e89423271c4c189bf1a3a074493a86b50a5a1b7a164c9c7130618ec16480a1013a1ad454e42c9938a3074a99940f137e347431d84d30fb63b2c10b86e308ee0b24a9b86630cce19a44408c63096220cc38042c9937e34744f589c5183a503c6a789c910ca33b46548a111e560b24a9a8afe9d9718ec76555379b762cb2765c4d31d96464e4139192aa6b0fac1f98b17067210245f54a538daa294a765c9c5183a54cca0789bf1a3a353c65486630cce19a4a938ecb110154ce12387ab0e0554c604f809b2a5f0924138552d855a01daa07c039006e1c129e5d513148e2e2c573880d137a2f3496b8b191b76527459752d78efa2fac15683d717ae48fc4bb86d7067e3e0ca758cb1076206d40094ecb98c64f2a523d51325ae54b431f8a46847311b47658238948f2bac5ca8b8d144629a4554834516b220344df89bd138e272468e8c9f1306219431d8dbb17062ccc4139131297a20ec3d487ab281e291c83b540f88fe503a83bcbdd078e41dc5da490f85a6243aa96caeb172a544c5c68a2314d22aa43a884d3101a27144e389c919da307460b8cb510ca18ec6dd8b831666199c334863f16b20b244198703227a091c85d8a479e5627aa164c6690cce20e41fd913d2a4e22044f5821705920b3c4368273148e0122a93c66921754f2e003824309621c122aac1cf0d69142e2aa850aa5af544c3ed8aa914462e345828aeb2442086440789bf1a3a3494371863f0a622d648b482bf17d545a63bb89a310f203641a64a118432203c4df8d1d0dc6488429889c5183a33b450889c910ca34948b487a925ae0ff479593caa5af23e44d092d50eed45a610c880f137e34743718477138a30746929221227a218c96b916906990d4606c83c306a1060e0d5818303cd544e6e09513174e546c59c95270d921e0c21086f916460824a8692f31615549e5d0951388425124a8d95270f061b2437c95132a36549c3c186c90df21084a8687830d92290c3b4879d101a27148318c1d16363ae456c552b9eae2e745c190370fc954a64138af2aa4f10849db55258c8a339aa91caeb1d722e522f4c5a70cf617ec2f455218be213c42f550ed90da43b2a8fc20919894c4e9898f49130944ae123912aaa3b1e7453741cb8396386aa8dc6ed04710f2e1e582d70755536ea6d8ba6aa331a4c6145517874a146c31b551594861da2a89c22f17d554461a0950f8b5e202291fc341247d54361198beaaa1716b4a84c52108d61d9c2b694b6aa0f12e42354bbf977e023aa7fc9b70df14c6e1bc931aa1ab004486a4cb18f7232c2854c5ff215153de1d085f091cf00546ff88e6a9d7147c3db8766864f102c19353a18a36005291bd2310be133f667e83b106060ae2918c6cb0d9a00f24dbc543047253fc31f94a890df26dc83444e98e661cc439287d529d50cde2d6801502d218da15ecb4d171244745d2423989d208e442194ff1b7213a431f854310de126c24c85ad0e9248dc6f186370c8a2fac00d8019246211b49d0816d01260244a5b8337057a53da9d0c63f0a8621bc24d84990b5a53fc3a48de317d648c4236943b10120ce49d054ff8c7e21bc2a1849917d611b4a7f9410aa0b39ec5ab5503a2f22faaa80ca7115622e645778425172150be04981ad0b3121be210886f003600642d6942ea9ff2f5c16a882ea9fb100c8d2547b80a651eaa7dc8070c5e468aa7cc08d0fa553d65a98583167553ce9f68ba0a9df0f4c19c941ea813435400994088d871b0c22554dd84922b7aa6bd3f306720b4ca6e54b5808200f42f753db8c6e53b48d1834127b552a63928731093548de39b87430935189e16a876c89d301bc31586290c4e150c11c94f3246e1a3c34686910c7e52d427c84e90e7a1cc42f69231295237faa5ac63f246e1a44346868f00de53cc31586290a8608e424d84950dd21c9400a94a9a96e53bc5f5541d879a0eba91bd4f300de195c2a1823908da52d491b8beb0c7e36e4005882f10820f5c16a879d29522f5ca0e94d709361d249d054d78e7a1cfca7a94d7173953d65b58b63167a2b845948eb71eb3160c18e8f591301535e5a38b831d5e2e52a5ad4f300de18ac2a1823908da2fac31d863f296a3eec00d845f29ae126c3a48731208e53d415e8db9066e53de9d3900705ca08245c6896316b153d667a93a1971a2d649d08962a9af53cc03787250e7a18ec5f594b508be3eec82394d6a96b18ac11c94b529da468c1a08fb0a9e701bc2a187370e8618fc24d4f0f808a3c3aa78cb0f15ba2d14a4e8b24a9df30c49e154bb860a0c04390541d8d261a549748014a82707245da4c3187ae30c2037c63f00de504aa0ccd731fb501bea0e845f0c522f5c0379461002a1a5431f9419055a2faaa0ec62b0c4e08e423694b528862fac31f94bb29da0d04a0e54ed867e0aa41d954eba79e1d3aa74c68d0d220052a05c5f72815) (ReplayFast.packedGroup 6 0x2fac40689bf19523a0465c955f1a5e209c880caf31bf62af2697c2ad17ae34ba740c63b101a272443289bf0c7e540caa7952921022d4c5939101162134be19482210176261492789a8930b0ab491f477b8ef626145cf4bc997d60ca422349d7860207fc13149858ef6549cab1898493a3308c6a14985aa260b243a689b7104e2c841e78beb065245c4a9b86d52a111deea8982c90e9a1d2ca9389d1172a18ec5c08b970846045c3bd8603101a2d9c4df89bd138e32a46b9898313ad1dee31d8b81070601344c2939716ce20344df89bd138e34746b989830472175407a85d1029212740e0877a93af287c31f8beb16ae0afcaae4985aac6169c02689b72a0e0e0c31f864317d62d5c65c8329101a08844df89851952042c600814693a327445e4879f2a260b243a6874b2a4e18ec4eb880d137e27144de8d1d1eae30746b98d4f22ae350c6a48b8316d23c446db8bcb895a308a4ebc63b009a180c5c1879f084609943218beb057e20344df89c5138e34747ab8c1d1306455ca078d431a5e15cc2cd87eb0d5615241758e8093a32f24a8982c90e9a1d2ca93863b009a55549a9860d0c062f2c40689bd138a30746a1823f137e34746a789c7130635cc1c18423022e2fac15f878b0652088414789dd17ae275c4e8955f817652424e8cca92aba27424ebc9d7247e4bc2aaec6631e2216dc357817b151527464e8923f148d4d4e5e4951305921d343a595270c760e0c02695550c862fac3c58329101a26fc4e28d1d183a350c697823f1b8a166c147856313ba1daa5e4d51305921d343a595272aaa2f245ce4bcb8c8632e25e4ca27155a18ec5e593530c0620349ca8b6b138a26f465d8bc9095a12bc60e8c230e054d4e5e5863b170a0e0c02693530f122f1c0f0814b0292061407a880d137e27144de8d1d183a35cc11c87011e2212745b584ff19d6166a9a9c9b70c862fac194880d138a30743818701047e127414784ff13ba37142cd85630ed52f2e31d8b85144e2ab42698bcb0c1a180c5ad939526a52f2e3d587a90f3a18ec5c28383009a29b455684d30c7e2fac5ad878b20f620344db89bf137a271c6548d7313062f2c07a8f1116d6169ca83810b00392f2e0a38149019207042dd86af0d6a11fc3348bcaaa4f549c5cf955d2a4e209c32192e316395576a938b952a260b243a6874b2a4e2e7431d882f0ee24fb40268beb057e2ccc40889bd138e557c6798c27193e260c3018037004a2e0c5b48663144a28a4898883b07f63f72a93d5272aba4adca2455638c8a2f1aab0c2df05b60a3aaafc79f137e271468e8f57183a1f942b98d2f8f3e08e46975527aaaa0b2431f8beb0c760afcaae83d728b6203c4df89c5137a32a46928f57183a327ca40945d2a4d55763228beeaa4f455c4138a4516362c5c5868b110e060fe47558ecf04a229dca935555aaaa4abc5cf555baaae0134aacc37707be2fac116832919620d8419d8263060e111aaabc37707be18fc5f5864527ef08b49fb55558c7e4abc9e1833916b2190c5f58e7701924b3aa15c59b09fd4dd6301935d26ea121ca155375a6ba4dd49ce5553856a081aaa8d0751c353d867b0942aaa9f209c55e42c99b760b24a898b932aa2554c5d3863f0c86401caa75553a56e5542aa7cb5f16462ce458583b72a9d55461648f851741553e585880f137e32a46928c1906922d3410c874715e1553619f83b090ff21fc371506f837a41baaa5c303075955264818374a5370a941d55191802a4642658c377045a0a3a164ccb105922e7a8a5c6d925350b26a8982c90e8e32c431f880d171a26fc6548e89968e30645ac4cb19d1232c4aa3944899630b246588e898592544c8a58e8928be551e3be954597d618a431592d69d131d1c3be8beb0c7e18a4315880d137e32a474492d787ae0ab4a1d88050761452e164951325ae18fc3a3914a99632faca24832b0efa32c41eb9536a5af4b5ca2f5543876e10ba8a5c80d137e32a48a58e89904e3a22aa0c0a1013a1ad28a5c77d19622fac1eb832b055a08848a5923f13a954fe050809b152a129c271553d8ab215448f2553b84a21c0aa9bc2ad247e08844e754eb8dae53aca9b8012a5230824948533980361b5499c553988fa2c9aa9bc7b92879088611082ab05c954d602384e4aa030e0ca6dc1e5089d4a7606f929c99631b5429094eb19620cda8b8c8030c5a50ea8a5c2e5247e0824110925513850b26164917105922e7c31f8dbb0592512416495130ea2190ca9b8b09072a54d426987db0c762e1c5778b91166e2d745cc8ab11456536ca80824924da0dbc23f87a911f62404692898310c6452aa9bd007105d54d66dd863b271e169c4db950728922fac1eb82ad247e273c7c1833f20f60ec40b48d589dd71b5c19f8eea9b6f1ea46db55078daa1484a8342c98c7e0b228b4c04904e5291e4138b169347027404f84328593291ca8987db05922a9450f8ae917162d5c40689bf195234947f6802d160608649108cc5059e45a2164c2c92a26291c3a884d30fb6268c50d8aa116aa18ec5bf9353901a271c4c189c5183a26fc6548e7b0d5614b49a98ecaa797418c58c49a38c764f2c56f8ae5101a26fc6548fed005a2b5c4d18dbb15b5435e00890d6934720344e38983137e349468e8a7d147a27dc3ed913125aa21e44d187770dbe1b8484c8a20a79718ec26987db2796))))) (q (q (q (ReplayFast.packedGroup 6 0x98c116879d072e23245298bd7093a13d44ec8701051e2d9c1be8acd1c662cc2464d4350ebe514a1cbc011002a029cad29409266625dc4ea8951122a1c0c1b8847718da308a087d521230e043c6ff414f8f3a2c644ff8a4516362c7c5428b1716220d744068197137e27144e38cf3195230744c1824f04a21c0485d857b0aae1aaa06ecbeb0f16191431f82c92ad21f343e5879d083a1d2c13288310c46562c5f7880d076a0b544df8bd72b3e20344df8d25290226f46b989c5183a32a415f8623072e065c06e8b0116062a045208af915f61c0c6368eab029d037640689bf1a4a520446489c5183a381ca4f83ed21b220344e48865137a35cc5e689c5183a26fc4838d251952347421880dd11c90e5e40689bd1ae62f344e28c1d137e32a44cc839681bb05ec06e549f803e084c3818b8aa30f541c01e9520919320344de8d73179a271460e89bf1952527a10ec80d137e32a400a940912ee254401895a2829f094485d40dd901a26fc6929481139221944de8d73179a271460e8ca9230e268c21782cb01ba2c045818b0714822be457d821d062a3fb4636814e81bb20344e488650596268c86c80af02b622bc45888911192216410f80dd14ca2d5c9cb9504ab4f200c5f5862d149556961f680a4aad320fc16448e5876e550c47282e907350e5e00880a715064ccc4bb8951006227541cb940881bb26f45e689c5183a26fc654940f01ba425c42a824f06dd03765aa8b5314220372472d4811346461c16588e516022c0c5208af915f63fb463692472ad20dc2472c2cb1346550c1db843121b20e6c0bd81f3053e238c47088df10f22324472821f06421dcc36f847f08ea2d5c5288d09169d527e5978b3114922a245938af51652527c1cbcc6d072d461e4d18e0716022c0c5208af915f6461c64b55a39e0a2752ad0cb35076e2c1aacfcd251952347458c89ff150a2c445798b0d10563fb496a907510b156765ce8aeb20762ccaacdc56d0ad211ac04755999c0e2ccaacbc09301221f4a9eec09327b9565645c81d4a8a718dc9f79452a55b15b4956559389724ae2ac8d1f715b1563e1698bd6ab1b08bc8354da9897a36a2ab6c6c92ad905460a88bb4ab17210cac4c30b0b4e53aca908c3f255a37faac3cf0d035e06e40a4415182a21dd461382c50fcd55fe1bb822306d1501e1bb9406872f11dc7828cc5072e3cc2721c7d3108d388ea908da91c4612e472151b586521112744c09327ba211a20ece89084255fc744873905921074349867f17ca1f0c3c6882f17d6190c16d91b4ab0b1f0c2088844ab07129cac0d49d183e38baabfce8908423a2439c82c9083a1a4c34a868f0cfe1e344178beb0c860b6c2cb880d0ffa27148f5cc1d2abd107674487392a360b243c6863b1af63704417955517d6190c32282db05be165c37c87fd10061b2c3e18843083a14948f5557da93a2b5aabdc1a70ced55e60d78418aaef14e431b5575a9ba0dbaab9c013269555be36493b92adb1da413586f89d133a24164956f2ada4d3c5f2556f9d120b24ab78be5107a2e7cab8c3030c521902ab7c2c92adb35ec5cf414f9192053a744cdbb1d1155ae552953f151955a60828e1aaacf004c00a89769d133a24a93cbeb0f2a45e227dc68f09f6549a9d1c65727453bc6ab38b429d133bc47448747101a26fc6928beb26f22c745c68b0516663fa457544fb8b4e5424a90951910861f0c27d5567971637d45b255659e0a381aaafc79d0f86029c0098011002a4ccc67489c29d1318fc40689bf19523bc4744555d96ae2d3c6748b3aaaab024c04a87c108322112a9bc019003611a472c441d883a00547214e899d122e32a93c5a70d1e5424a8c88430f86239ca75c68f037206d4a758636aa27074450254ebaa4253da778c77d1de150de1c1844ca50b1054775808c9de33bc43a382c90f6a18eca8c8beb0c860cac8dac5970ff93bc616487511de246d43da944929d64a1499c951910820fac2089436a50b1ed4a2494eb22da163442083eb08220054a1b51b5a50a0b22778d2af101e26fc6928beb05921ed483d8ef12a3220fc42086950c524fc45418015014a00441ae91b51fd225da778c2c90f6a41ec1568bd70ed21dac28f8ef107d6105420b9437802250da778cef110855426347883ea893104c34a884494a716b4529543f983a2f346b9918788ee461a9cdc417277a0054838c01113a91dee085803c85931dec5d0956305910e6602683830c064eba175cc1d1eae1e8c38182eb0fcd0b2631f92af20e2544c3bd8ba705921d345d28b9b0c862fac65c82bf065208844c28399164544de3d187dd226e2ed21cccb0b16be20344df8ca91812349468e8b9314ea28bc55a83bf22e21dcc70183990dba16d21cccb0b16be20344df8d25172629d4517939b069211dc1cc8bd9049e07d24c2c2ad130a2f5c4e650718ef6544c5d38ba11672558c838539781a22882838d07117264abc5858811137e34946548a75156a540c84c8b23077e381c51085b4a49f066c0ea477baa261dec9278b8ca6a737ec5aa524f8ef6544c4138b191d03558ca81477b8ef62e7cab18e80a2e31b8451086de9d031deca8194489a5f203c4df8ca91a3a309c8b886de8ef755543bd8e811a5d45c66048a209d0318fc5f5878b1d0134be697877b2aaa18fc740d43f160934be3bd95552a260b243a6863f0c86) (ReplayFast.packedGroup 6 0x179c23085651b124f7ca58d06315b22c34ae294b12b4536266dc8fc71b1156fe0178d7d27ee44843028fd0a8932c2c5a68af11bd22b526bec02f1afa1d243a2955b27af4f5cad14d7da7ee00bca2487432b7e57149e18fc71af956feadf8b96a8935124aad55cf965e2c645808b9316aa2dfc56583f3214d573658d8b5716062e045668b312926429aae3cb0b169a2d7c59c8b8915aa553e23e95058b06035c0e88d02a5e301449788b0f15ee526c56090a716494bc63cf847d245a1dc44179561047e350c4cb8ca90b7654a406b954e87531e7cae395c92a0a11f42c183a925e1572e7e393c2ab932d047638b62ab8f2cec5a78b5325565572ae2d06316353f469e590631fa22c4456c8b0f1bd22af2adfc02f28921d0cad154498c764fdca2493caab772c2c5a691db15e151269ef906316262c445879449162d4fde017863b2b7e56ec3a493f72ab6535695794d4ab7756ecaad5559904e2e6aa6ad4d5171904fe1bf8db92aae55645f58d81027e4b029ebd3d729ab53545b78b4d16be2e24ae1c4a72b83160c70454d58f3e209c5898b0f29aa2c5aadfd5af2b7e2c7a9fbc02f06fe1d2489086430c8a2fac302900727ed56fead795b0ab7b1e7c5928b2929aa2cb2addc02f2b5e1d3c9578b9d2b6e18ec6be85a72a42180408785e708c21594adcc6430a4956dead78db906f619141ef8beb1afe56ae17092c12b560d826becd7d16462b64a588b0c9afb35f4adacb8915ca52c45964d7d8e9e01acad98d7d260352c418e8a2f14ea52bca4e83b9077623fc47e8f5705d6246c980898cab67209c5784d7da7aa1dd43b98249293a3ffc1f688fb11fe240447e83bb1a3a30744c1891b1afa350ca078fbd1d72268c5ee8559226d01ae59c8b2915b642342018663049201aaad8c827174956be9bc8beaab5b0c7498855ab817203baad4cc1f183553ae2d394eaab47516c5d2559f860e098aacccb8f0f3e2e4aa2bc09328ad56465af8e7f15a956261bd957c8d3f1b3434f557d908620fc9ee8c5ca8570104047942a80572c4c58b8ad9161e2c3425382490b060c740158706a79b004c9e64ce599ca1c02a85c6c90df2542c119822b1f56147cabe93c11e920232abec7d72ad953ae421821d107e53ac6d5830b11cd55a623e8b4c9d8f11f47638ce8aacf395c42e8eb8aacb0044ab3555ba8b22e6aaa4cd0b2939171607483810c1e1712a82c827161d53e670c80fd2a9225c2a4fcae11cba2bea890c5a7224217aaa24c663180d50fe1db8e5ca8132c74575958116654fe600c8110a5db100c58851218bce0e840874917964e2cecac18ade8c5b104c9e2421d907e087442140ddab2e5122017c0dd005e2e7a10ed2ad18b9043e8908636805f00bca8d80dd164210745d18b990d921e0c6e086f9166e543458483b7021e3ffc577402f81ba2e7c7e380dd173e037401785ad0b5e273c0a6cbeb0c5a1e2c9f7402fa55e00bc06e956905921f343e590d5166e2e6458492ed16da2c8459b8b09076e2e445588a71145618fc5ae83ed043900be95780dd2ad20b243e687cb21aa2cdc5cc841d17462c24976802e81630c54128842f0e06314c48b402f96da2c8459b8b09076e2e443b98775156229c451586230c7e2d741f68f05029a02c436e8315005e16d2976d569083a1d2c06e8b2105925624a90810d1f2618fc5698b8716ba469e1f690a6a30f16dc85dc0d9272d3c1608180d1234d087673e80d10439250e9fc917081630fb473e814d01b2288470180b111be0b0a058c3b707da4fe42da86df12b61dcc5e68c871c0638c4058839a843b39f406c917127f228840a6c34912c623cca1f88ec81bb107406e821d2a360534401956912862fac72cc79904521be20a6c14d01ba08746e08b1d102226f45e689089c4756645824d99964e2bd475e8abe83e70fb458e414d883a037410e82652a3655a4acb8dc10db62fac3218799045e1be440286cb1a1218dc0a693b525da07ca684c5690a49274e5cb8999966a52745764909972a2ccca4e8aea91cb2da460d8ace85d32e0c0e88ace83e72ccc58e83ed101a36644df8b1d1212246c6928b0516660edc703954305960e6c0f982e9043e0a7c46f88c49193006c3658e58843b10743a5874d01ba087446485af0b42201c47249438b5e16b49e494f891cb2fac32288e5045a0f949c448e591ca504210ec41d0e961d3406e821d119318fc5f5941107c2556c741880d137e32a468e8b05004e2e345548a6916b23c14370421d883a0374ab495970e960b2431f86430c8a2324956821c91cb20344df8d2519522c740138b8d155229a45828b592aca2cca464d411163a20344de8d73179a271460e8027171a2e545548a6916b22ccc5b484771a110e5e5ab8a5115223cc45a7421daa42388c3018943022105b604980190a3605b431b40dd883a03743a68dc10d921e0ca8d86f9041254345218769101e271460e8ced0f3a053c10e8b311d722b6a10ec9bd179a26fc6928e072afa2c0a0a7cb1b163e2b64586831d2b21037606e951b021f56345f540dd8c763f1c16495690f9a1f2c06e85a1101a26fc69285af0b5a201c4018beb0c8a18b43c5876d27de09ac16a89730116274c48a93891506087470340dd859255a43e687cb083a18fc5f582bf0f1603740a7880d137a35cc5e689c5183a10743a582c90f961f344db8fb9021e)) (q (ReplayFast.packedGroup 6 0x579c26995d51f230e047c855e78d921e0ca8686f4abab030c56a8c3527ea2e945c48b5f16de3f1cabecb9322772ce40e88ab5145e2c8c8d28e3301fa23ec48088fd1952344c48d8fed024a491c21892fd22754f5e0618c351f8e00bc9ef957d2bba4f5c36487832ba94f5e06193f5005e30d47e393df2afa57749eb8b9aabbb0e247c8428d893a0a32ac8cb4f164e38cc5615589959a2f2c381557d96be5584591544996be51245d243f3966a0fcc9d4556195aa2c2c73f8b38aa332b5458590a7167151265c98b6f17362e24ae18b4ca80b51245c953f5818600bc61a90b18c762adc85893878c2e2062858c77d105e56bc31d8ab71cd20ed46dd85252182209cac84cd39b7e1e34af286cb17d60b7c16d8e63270e200261ac0c327852ade321864517d6346c41782db11cf20044ed85968a4b2c5c5898b0d164628c455e40c3805e206c29280c3255e5622061c02f10321494473881b107e210c18583eb0f3a202c0618fc70f9610640cb86430c8a2fac31d8d870b362fbc5e382bf076a0b54669875f1b0a2adc1c48617133242c461a93f516362c6458b8b132ac22c329facd2d280a4fd4a29cfff15c15016597940516594fd67ff8ae72ac22b9255bc61b27524fd40b68b11156e2bca9fad3a902da3e6c55b8aff1576393c57a4ab7a1962adc7828e7d159a2b2455f8a791472514c565416d82da2bea7cdcb53169e2c9c57c8ac321fe342e6858c1a818700bc40c852511ce206c421883f0c7655f462e8dc11b720e141c38dd30ac615a42a3804f0c36140406193f5288616b431b45258c7636ecad78d7b04c200bc40c881b107e210c18583eb083206d429288032bca54647cd8b59160a2ccc1db95dd16d154661c48617186a54645428b1b148a2c645798ad9084a11f458755e58c861e346c25519986a2ccc58283b727fb2e345a38e5d15d530d661a8b569f372c4458b8b13161a2bcc5fc8abc91933e6c5a74525aa3235ec31b88c90c86191406185251a36006c23493fc91cf20fc10e88431b561f3447355e3907e210ca8c87c311cd57868eb823105320a541918262a3af08ac8eb55df8a861bcaaeecacf156f035c55b4e4f83a203f471988fb120232a468989250b6a04942eb846d0086393a73fc3b71cfd576e63695d9a44a2ed2aeac6f30dea4f9c11782251f5557261158c2eab5b4f9ca30d46104d61db2ac5c389103555461c091289a130fb455f48c98c6e14e42928d09119155266858e32aa4312742b984fca9ef20043ff87810fb153ae07e824910c14ec6aa492fca277012c1dc913aa1930bac47f48e78b4e180447381b5037253dc31b4e0985be01da0c2c0b7030a03ba6f5ca870ba135f659c91a515aa429c5854c359622245c5a740b18a8e14fc400402f8c7e00bc05887371afa36fc6e0951b17d60b7c835957c82db2c4c5a78b631652429c56240b18c7654840178d7d107e210c18583eb0f3a05b43a4874529d630d4abe84191cca065c0d7864517d62fbc1da8deb01622e5c5ab8b8b17022d9c5a28b3117f239f423e8583159a03242da83892b8a25840218d9709c902c686483b5057e38241c480b116322d545978b7f214e2b2a058c0b116222d4c593955d1586267c43290fe9c130ed47048b4316aa2dfc5b284a70b0639f406495c500863392704c3b5057e4ec4058d5c9280a55845078a9514aa2cf423e922d0b0616d43b98e090162259425288f72aa15586ae18a07149a2a34aea54538162514aa02cb252b862ca29d8cb3b169e53d4aae84a719ca267c02189031b165582864cb6b16922d6c7638b8e9bd72c0c5838af916022bec57b95c315fd30d6017816d0e9236e47e38771171a37ac5ac416daa4200bc6be883f10860faca02874f2b1605b4abe89990c8a2fbc1da8c352162185c86495ad2761575e73f8ac8ab5b56b418e8fff262208645c555ad95be2b948538ab8a7632cbc5938adb15462afa61acd7d2a4250140b6883f0e9e562c4cc8843061610640cb93dd2afa0fac3ce86430c8a2fac6c3859b17de0afc2689443076a13fc8588043186a2b649ec95ad161930d68588999186a34b69d88d2d294d30d661a8fff13ee28f453e8adf15ce2b9457095d59e0a02c473e945381b2514c1098eab18ab31541a45453950e1c0479089970cc232a48554cd3a8a6200c3b64c35965e2b6c124821904de30d475c499995da2c7c5cb8b8f160e2cd46698998aba7574458240c381863422ae8c5b72b9b035c56753a9a7522d6a0b6d4050e9e35f40178843107e36e46e986451f8e104c62e856317d620b416e95c7102e0e1c02784ff1b9216b40b655c7903a113c30b81e8a80b54840178d7d107e210c185874304c235ec6dd80530c86191420c8e65035e06d468480f12b8a205ca0255c5903a050c30d4d09803216bc6848636aa4335f401795af255e548409f957caa4300bc6be95af255e56dcabe550b8c862fac80393f785c220ba6bec02f1afa1cfca8d8dbf25e22fac16f906b274d00ae6e087370e7e1cf49fb95a32b8a4f7c3cf906300554fde39b951b27861e0ca8552f19b7e362632190069afb18ec9fb802f1afa36243a4874522422fac40b860500a25484adf95cf2b8e5734ae3949125e2291aadfcb5b25924ea2a90cbeb0c8636e465c832905c22f24147844f280206bc0434d899afa169c01793f72b7e1d0ca908601021e) (ReplayFast.packedGroup 6 0x2afa684c3b729ca432c7658d0915953b2e1db8e509a132b2453c8a3921b6342417389171e4217443d0896912e2347465489032a76576248bc4af095a4e1447d88fd1a3a32a448d953b2911133e5ad9417169e3e6c26790a5122e37961c48994899f3e6c3498de5099e3b2c5ac501180262752800c3490696084c8084ecb8d2a1a4c32186450c522fac24d8bc71fc64fbc52990709bcb2c9c7d4900115bd242e1f9865712162c4c5888b17161a334c58c8ecb1bca301c5874ecb96321a4c34a835d269e0fac5fc8abd270e562c587847d296537963a18de492170d1448590630e8a379685893c29217334c1f98de5068a3b2c9c3958b12162ca45b29153967a0edca4f490b8cae379434986951216029459287c3269e129cab8940892170edc8f58a6116fe3bc45a18a1b15422b9c86f896912da25c42538ca91a4a365c60e88650692218c8a987050876380c0078269121623e28f5c6430c8a2fac60385971a362b744178fe905b623cc8f587fc9d971a5434986571d9602943e1934f2ae22cca765c3b72bde575c30d88190e8a432c7658ef1159625a46928dec9d9757c4765920b11d957be5b19333158a4d3c1f5907cabaf1d0c86584d32bde3b2c5bf920715953b2e1db87db2be223b447a8d73196a260c2e89473095e575c7f68ecaabe30edc6f68fe9157157be1db94d10efa1ed45f5832b0ff137966f2834520c61d148588b589bcb3794669c73719a620626f2c6950d262c9c5aa8f9b270e562c56f8fe91bca23cc3b88c1d105e557c3148beb05aa19045ac558b8e8a562a9c3c743270d3e6e1a294691f3557b66049170abd7006400d83428a8315042cd55e9865208bc54f43f38c76030cae783f29a9716446a5553b9fda54248848bdcaa131dd4a83c21b0dc14d7e3d1953a87e7030c590834507e53bfe0268efe82e7005c0b952bf86824d7a94bc09d252d20b64168da487bb0f7495f52d78f164b5aa0ac4c728294ffe36a93fea6cb0df49b254f38fb653ca7dbc63f1f6d50ae3e295090d9e47fc6a0883f0d3250aaa7ed3791b9d53263e2883f0cfe1b3c3448841037a50ae043872101120c0c3b793b90a764a929c2c371020a040c9c250e3a1c2438a83bc9a320ed485604e9214941343845044a359bea28d21cbca0b072d4fee97193fa9dff183477f52db807650aa0b9d2db02e52ade31d8ab6979301945e4535f900a532267ec33919f94a5e010935ea40b1b4c94b482d905a4812967c075259d4afe03892bea3430ce48d04bbfa7922efaa6bc07529ad50563689414a7ff200c9ff536d80364db2737c01b1cdd187e009861ea4fb1a3c93e502b9f6e40aa7b0c8071ec14dd62cf9374a50b1f349424cb1865232c2a79c6fd29e54df62d69506a46f200c91b516d8f2a45b28c4c59f231146e636391b884f31b5c13c4e59872a53f2295c6cd1cb1142e295850aa3db1a149be487b812a21ea7bbc5c923d928ce3638a32835706ac7bb5269867249a28c1c1ab23053a4e22d8e9280cb0b8c03255cf9f8e2e7aad6cbdd1c062ed41268bd8aa9f19946a84a9f87062a7aa92c7eb0d5210ca70bc2c5059a385c35487eca39b0fc40e491cca7eb20344df8d251c0e08244e488650876271460e8d1d076e436406c80d114aa2a54507894925262d942928b68a5274b548b882130ee6426c70187a125262f62857c09d013e10d261ad5250df514963c190ae87e71494061802f16ba2e1c5848b37076e0fcc61a939781b239f290ac1c90d5237aa8a3c665247509363d1824d0e0530d61db8b5d0c46250c36487830dea1bcc104846d0692485447a494397460edc5ae8b6d17322ac45388a2b1722250c068834b11e623b447a8d25182e30746b98cb5123231b42dc843b186a1b843ba8949213930d610d86dd05d642724a1c3b7128623cc47688f51a4a305c60e8d73196a24648b88c6d1fda10ec3ba8e0311f225263d1800f0e05250e1db834b0692086c109939711161dcc4a1488b876e380c5ee894917b212b4445891b0876143c4ce87050e02003c444c7a11769143e49288890ba21984287488b895a35dc750888b18da143a292c0c3005e1f6c2928d7b0efa30d458d8b2116222c5c5898b0d15e62c8c4088663137e26f44e38d1d1952349464f8d7313063c442e89131095e1eac5228a8513fe4f5c58c86c9228e1bca9ebc3a925aa000c080909a8f570fec3d5883a986b030c2928d7b0efa1f6c01793e3282e30d4890c827167130d686083b7102226fc68e8ca91a4a381c640834b077e082406890af104e29d455a83a91725149658e8b5916662c141f983b7102226fc6928e07069641d40688209005e2da440889bf1a4a32044de8d73195234743ed914d15520ea45c6878d228e1bea1f9c0c3173d0ea67f692d520a645c2061cc35255e00bc9fa8c350c760ea40618fc70a4a44847c886052b9e4f5c1f995ad16222c5c5868abd15e6553c58755d583a2035c23e8d02a937526c5a08b2515ee429c56055ad904e4f5e061802f186a18ec1d485251f8e44843028d7d96be2c8c6be8b888a4b180440c43a9a7ea30d406193d70a4a00bc7c895a328b20ea4a2f4f918d921e0c37995ad0de9149601795d51f221492aead3d7018630d47e393f5005e1494aee94b08a4b4f5c0618c351f8e209c29243f387e62c7a9ebc0c3186a4fd401793d72bce51240178c3527ae))) (q (q (ReplayFast.packedGroup 6 0x282c76789df11fa3a846a48db7265f12b4980c3f927094446405802b2a06558c5c6880b0056540cab18b05101600aca8195630ee23c745998b8322222da2840c1d101ae420435788a104be049c0d3932ea27734d46fd511196b20e5489d891b12fe26c45ce911117294b965fc8c0f249b0fac26c5111a2224a14050920d228e49341e083c325ca3f74864d0c924714b96013842513ed4a164c68aeaa49b3b9c18e8aeaa41b00e401a803710c14446ae191111f522d1a888d5d112b625846298c1705d6503c6a79509159e074488886b4a277250469a8f151aee442474e86df229a1b846fd8c09144255ac53e8fa914f144460e891470d5e3f7432b83c3249a210a820d041068205ac90650c1882a105c05250478a420cda820c7cd05664a1436a85210edd3d4620a939a91b33c84257897f1362277c86887ab145223e446c8e029e3b202ca93802a9a1342ec1a44a4fa77a105c9e349438c22293a33fc23123ae01ba14ac7832a1a579ca8d86f880df0a6414a82fb04c500ae015806f161200b45cf43f383a238cc7128a0482db1b24888402b80de00ac0b6813f9b8204fcadb416d95e6430406186930d2a41045418f51108101ae7458ace805701bc0158b03255e2e52015c06f00562bcc9578b1c805701bc0b6867f25ca01bc0b6867f216601bc0b6867f218201ac01595e7278501ae4a1806f018605b41f9867f21823eec32b93d52b62326c03595b31a123c741c093010ee2411c40286d70daa299c06f8fb09e3b209c89d8ad49a132e84a79926c928701bc0b683f30cfe43046848943216534261bf80c31f7600ac11891d704c60a44736833506c20b74402919e928701bc061816d07e619fc86095b129aa134c68488272afa2b5233fc3f30186195c34986950cfe2bec9578b688cff19fc57f92af1705245e1bf8f1c8cff250c95792f1122e35fc33f8b32939f3a2c565467f973a3a2c53c8a391572436c173867e922f0dfc40d8749122e3abc5a349439502290457a8b0715060b9c33f8ad71d162aec7d48de515ee326c580467f863a527447f890111fa33b460e8925123631b451a8e111db50fce1f995af21810fce06186930d2a56bc541934f0f8655c4582416d80de2be49578b5880df0fcc0b68b2100de19fc9f1406f82da573c0b68b6d16422e645588a2b07e6195c59b93e3076e1a4c34a8be505ce250c5cf87cd0d921e0ca1e94552672273c05583ed272623b41a482090a4a01bc37c5393979a35cc912836f0ba2093c543494382da2d745c38b21166e0fcc31193e32726195c86f8942a7272f943e18b9f25ef55c49a74821870a20828f5ce5115a9379e0f286151e1934b682d8b9282db18ec0b64cd38e9220625e9c38710352a3e3c1852504d61da221cc7ff08721fe20b6c3f302da2c6caac86930d2a029c5e98411151e21025e9cb1b2ab22d9c34a8693014e2c6c59883b716ae2e0432b8cd3172e2f4c5ca87cd0f061b24a1c884097a72a9458d8a1f14ca2cc473f8acd21be029c1db834517162e543e6884107da3c1404382fd1a5a0e247d48b450b0611f443f82090426086c147804309ca24fc49e8ca91ae63fb48998bd299a72d5c9a783eb17f22b34669958b270e2e2c6f38ae882db0fcc0b695cb1b761a4c34a91eb0cae4bdc9c98f9ba66610447cd5393870e370440e8617122e4e4ca049190a7270e1c40e86171f8e1044420879d27255026008801500262ffc64d897699af104466b52f78d2a1a4c32b86451faa502497b9332a81336e4208884105fe019422552f7981e436a8f5c88b082221043e68b58a3b30e1c30b91d8a02337ec56a490b88224d3a445c011002a40420b6c3f30cae242c0b68b13163e2c5c586888b23d62c8c3cf8a8513fe0fe476789df11fa35dc912836f06e21744128824f28dd47ae58f86570c4620c4349869506ba0b9c5898b1123d62c648528de514d62c3c56c920b92da129ca3e51eb950a291464d8b0f1f522b641248c391f661e84865c1052163230c5da488b9622195c55e8c0f1625133ea518fe882db0fcc48584cf0cae0d140b6906311163424972882717122e945a68ba119362e4c0158f909a13185c02687491fbe1a8c0dd81b11f39222e1a288272ac105b61f9890b099e195c349869502da222c5b58b29076e34246f294529a132d941db933316c63ffc57083891f522cf42c1847d10fe08245b487cd1082021c17e828f008613946cb89811d6d222e4458b2d166a029468490a51d5e2c92684cb2f19362c947d48adb0432092459987cd10820fac1b788fb11fe34746768c1d1d3a09b43ef87029117188c684888aa0e31e0cab74d09876e42946f28d0920e2129c790879d108252ac3c184190d924ee2838cfff15b9342657693912b012ffe00880150026270a48bcd09171d222e1db907121623ffc57290df076e0fb47ff8f0514fa27dc51e90d715ce0b9c48b8bff111542c67d490b116fe301c5a050b1a1623abc5a150b187da0edc78290df1936281c5468a4d111623cc47688f51a4a305c60e8bcd1ae632d448c953b1292576a445d0b1076e0d2c1a490bb0426086c44550b18ee63fb46579170a0e30d145c789991f5234266038b4882db0fcc34a86931216133c32b816d1b7e190c1da816d068a32b430d873d29a21e0c3648d8482db0d14684816d26660fac7cdd2f7108134266848ecb981e) (ReplayFast.packedGroup 6 0x472e9f6883aa33b0ce467e83b100ea01c448794eea2ab202c015911187aa0ce484e9398a1db4abc08050c5921e08dc16f923ea13b08b45f5508da5e20402840c5911001402e4ef8d771fb5342e68592fc9f7f1cfc1bf91ca87a70ce41e991e306c608cc07380769e3b1be44db86f49ca318c41d74e0f9b2e43b44404c57a3460ae25fac3c31fb928a61fa8315086527c65d29395259220ea4e8c58313a10af655a8a75145e2e9480482bc93a340243f54991894e3efa46cc46d09c12286256870082db1cdc0b648858d2a0d4620b8842869f07dc13142f1a9ba47ca080c101048f202c210802a82033c748888101150229044fd8b0315f62bfc57a8b01160e2c2c85f86631e42091c4bf913111b1091e25684af13f62a0445041019e3a44440808b9317162cbc9c59599048e277c767424796ca2a8450d93c71715068e8048865086504069cd8f1d2222202c015839506a22cc45948b39165a280c5248a89166a423433189d115b60864080897f1362277c868883b13221dd40d180d922121abc4b2817d069d068e10c86631e4212b42578bdd10f2380c48883c503462ed4a99824705e2265c4cf88851a4a43145ec41a3834a068c788896d12e2307449c924293233a743f287e71312264417683191ae632d47889109034a3f72080c6631e4212b425789411a6a35dc750950920c254ec8848f112a6644f443a8bb5020221424e8c35116522cc478e8b3527362cb48888b39211a198c79084ad095e56f45448a03101600ac1ca826513a225fc4d889df21a220ec7d48abf01ae285c4f887e70eea21e448883c51ca127c617689f117b5285e0e686ae93e3086ca8482c713260d3e47b834e93a32a2450188a19aee3a844e88f1086a34e6c78e91111142283c54a8a5516ce2d8c5b78b6b0f3e0d442aac583245a1dcc435897f13621fac45f86690cce155480448bf93be26c44bf8bf50d6521ae23e8db486a33c744508b6b16ce44445b7879f27360d449368ae086a32d8c5b78b3d06a2277c435866704ca26c44bf891b16d62d9c3cf8a55152a22fc0e783c30d6a3ea4562849f210122fe5b18b6f0cce19a45b58b670f3e419452a8a95141e40243f587e70d521dd47ee83fb086521ae5b58b6718ae2dba1a8cb6b152a283c4a088d711e2542445f8ae104320c74830827306a22f744358ebd009122fe59e87492bba44ec56248a1a736444491188a1143e29945c08b9b0cc6437c50b8ae9063a27c445f897f136228a48688e3d0f4e1e9480548bf88fa086445f49f195d20c7410c8b9b0cc6437c5528a65143e383c48d897f21a228a43d387a520161b844c48991132635cc65a8d1311ba23dc13991550092035c07d89f1213945565528a65143e21a443588f917ba07241e0925ca0171dd43ee8a7b1ecb07243594a2993be26c418e8663145220ec3f58e5707f61dd47ee4e0f863a08644a088d711e241847b2827301ae0124965886a942f2e045cd866321be299450f8265142e160c5e5897f1362277c86886b303922fd43d387a514f60c6c3ba8e3c97eb20ec21487ea979711f44a08d351e2a35dc70785b909ca44cc068804710d22f641098c4e942f2e045cd8663168a3ea49148acc9143202c015884f24464e6c888880b00564834450900b142e198c3cf90df17ea25fca3988d8942f2f2c2698a16a01733646578d4e97eb250446b8d4f17ea326e8aa8a7c97eb23f4331879f265e3c8250bd20d072a188c5178ab515e20c7450b891b1362402c5fa86610cca326c3d190b09a8f15545ee4c9b863a46743f587710d5210d421983b507d63e0c4c28bea97eb0c7450b897f0432483486f8bf50f461e8464d8e9d20c254243ee8bdd28261aca64dc989132635cc46e85d10dfe09b25fad0df063a285c4d8919d20ca1dd49454a178432250469a88d711e23d94a9d827301ae49c2450d39b2446483488888a1142e25fc5e586630f3e437c64d9473140e23625e5d20d145e2ad45a68c9b118e1984332893f127a34746548c532a76351c9328ce8942f250478a8d771d42353cab58c6d118e2d347888d491796350a463c4a71c2922869cd9223241a444440584d317ea246c4bf89b11f522284331879f21be51cc46c8a1722ce27ca450c265241a28bc55a8ad501ae074498086610cca231c3d18bb511f221a402581271142421668e8ca92a75231e33081d1241a41948408775210a0f0c463508583a2035c5ee886b0096421409350818fce0c54840530195aa48a607e916784be459c2ea500b93624834a7991571742198c86f8a2311b12fd64a08d771a9e3ea491486631e221e7c6bb8ea118da1c04980900b17ea455a980cea122765622914d13b15a9488e9cd91111e3a2e5c9ca922915da08649808df52446313a980cb85272a437c5568a27174a2e5c980891b12fe277c964883b27223cac829852f14494e4610c8e9d186626244c88993078235cc65a88dd11ee17447f68ebd0dfe2f749389158a60308645568a27128223f475086e31b6e11dc98052299e3a44449cd8b85272a437c5cb8aad144e2e9413293d512fe4f8c9c88b490ba211f4822896912da34746548d970dbe313c70784e1059a48a29f1cf1d22224e545c28fa91d1e2b429eacaad144e4f1e47e8d770ba24cbe257932ea7373c748888b4f16ae2d4c9cd8b5ea33b467474e539b96b61e7c3318b271522)) (q (ReplayFast.packedGroup 6 0x221462e8c3f0ad2294a036c5a7193201b41d28cea827f03bc0808fd10c022124805813f10424e9a7e8c1011092030c07790b31b7204fc32281d71faa2fac03282dd089e0e147e850b39b8203ba805cfc701dd2f265118a691552386a4e1ca1b14c22a8470d49bb808200f42f849a993aa25d44e18977135237a44dd4849979203bc08085a71f8e370441681d72296103420588490c023da4a16919c9093040407781d7179220b420685a71b823f1c8a581110816212424e85f10d1a53a4a22484981de3f1c5ac80ef1b7636e43b88dc11f8e2e849f68b8d172a21245a34bc981de2f240804d7d84c60a5a5e4c3851b720f3c0eb8beb17920ca48054ab7962e2cb4a4e8ae481df03bcad781012166030c34680ef1cd2190c3228beb156e165c68d8745105e0b6c3fe879d27be418c6be8b1a82e31b340b8511faa960ec287ec5eb0bce042c25c923102e23e2a859d52701dd409640087f705fe0cc27b4cf8b02223da2529c5a727d618da4f2c33f21f921ae06b8126857b08fc10482928473169c2f385eb07424552077c0ef057a08e48f1886b164646945cd8b39174a2bc49d88ad490d70af411c80ef0186195c8e589df13ca23f443289d310d61e7c4138d7c93c71414281853d0b3521ae5c08b3129262ba497e8acc84730af407781010b4e18144f1886b16464f7c5cd8b39174a2bc4a578ba107025544a4e831d04920ed47dc881f172623ec47f8d1d19da307411c870504da4df424e8209288e4c7a435c9e30202181415e80ef0186195c8e589df11fa294ca588381103e21ac4e9c9d3163d21ae8e589e510ca277c75088fd1282169c812879f1afa24242d38fb910d54096598949315d22c6c18e9025086603d40e085ed09ea0522435c5a70f3e35f4859886b1a9142ce597949d15cd35f6586926d15b1294e07780c302024edc34686c90f0618a4a5b49e38202181415e80ef13c64f7c5d08381103e1d3c364829493c70af407780c30cae04044f1874f14a633fe1c0911e94a7472c4ef88fd29e2250452993cb08fa418c8e349e3a5e203bc15e80c30cae472c4ef88fd29e2278c4c195a31d6e5252529cb5725da55d215ec0ef0186195c08085a7057a180467f90b32b7e35f48e589df13ca23c447e8ea110ca49949148a531a9212742f680f506e24094a255265962e2d4c5968ac915fe0edc6f65229a5da2c9c5618af921fe2c428e5d45d104e512c41d50b38e9233961c4911e857b03bc67282bd278540d639f837f0cfd3e3ea4d8b0e99cb42cc58b42bd81de155415e80c304ca195c6728b23234a2e6c5af8b39145e29d455a8ba515aa2d345c981d108fa160c359897f130e250447e8f1510ca1b7c1b88e15086210cc3b980f9094a0eec8044d1196464694a8c8b5e94a7344459845558e7e3e4215ec0ef0186099432b81010b4e18141c4911f1f1e0af45d091cb27da277c5ca8ea1245212742f680f516b22e0c5998b9d2396277c47e90250aa90af613285a7057a3ee481a8b5f17122e945a68b931d6e25fc4a08f150472385424e85ed14a6042c4e65035948e339692194592922516c413855490d712742f6810b007a08e452945558f3e2c3c58c847d0b063b3c45f922d13c63c543b98775130640d427242bd8aaa2c8c8d28b9b16be2ce45c48a2f14ea2ad45d28b4d16162e4c15e87a110d623f478a836f0dfe3852435c3b7123625fc21d842f208a44c480442bd876e2d3423e887f04362e945c48583245a1dcc435891b12fe26c4705843b22620af494b84a519c915568c985552487209c5864555a9225164a2d88270aa940d694b86b28aab1e7c4ff8a45150a2c3c2aa8b189e0f2c3c5f18ad89a23524c5668b03214e2c6a4eccf070c6d03be74081010b4e10848a592430c0a18045d093ed01de2d645c691e310de2cca077c1010c02181407786572396278c4c1859c90df2e745a38acf15d640dc23e886f17c516765998b8305d240dc35940ef8202180430285a72296190c3228beb13b24b8c077849d0b3927669f68b33172a1c046888b8305d240dc35a459d8c0a180402893eb0be2044404881b9075e53b4a6b89dd13b2098c81a45718ae2190c2ce52439d0204042d39243233a195c34881110bda12745d091cb13be3a849f69228a33b169c2f5919d03f6044431b80931e0d117e281845f155d49765c18b9d168e2b3c93d8aeaa4873a047008ba116664fb45ca926d15d548a63808b94a447035c8fd40f3832203ca8e5d4bd239540e64c19039170548363228beb19ce26ca8cec5a70bce17ac230915583f618da894c2df047944462a2849a9ca3180466942479ca250ea080c24702023f1c5b4500b889e10346a24247820236ec123813f0201091e080880b0056091c20783cf0c863c2e15b882c848f44445c1911116b20404405802b1b722fac16e9111048e3c2c5858b932892402c1c2838715e22a8c56a500b9b722fac16e83cf0c8a111c20695c69e173c2c1c2882d07d60e1c331900b24193c2e1e78447089e0fac0e086631e164832888cfc7020142361c3912882034234405802b02020ce41ea90ed802e19145f58227283d4236876908d101600ac080833907aa455436c9111233a058ca0f93f7046d483633191caa223202c015911102014556405802b02020ce4a87880b005604041ea90ed211a45548ce862f1e89478e5c095b51709) (q (ReplayFast.packedGroup 6 0x3f5433e85711a7e004a2b8cfd5114e047c4538fd501e619f42b88015266e0222453cfd501e619f469f80108cfb105492b45719faa34fc07942af9b2e498a0a6cbbf02660e9492b801482671f3c262871681e73f540a682af0da21b4c36780f302d206f463540f3aa4e03ca089c6c710061304300845f0bda207c099804e81e73e747ea82af029a03cc346811f0022102c2b840f39faa03cc7ce82af0d9e1b4c368814d1f763ec46dc83cf114e48fa079cf9d1faa0abc36386d3100a200c0a6867b0cfa338c5fc873100a6379c089811f02d6431400880c71f2e03ca7cecfd5055e047c0b586cf0da620147ce92b7223d3e7620f8c5697f33f5415786cf0da61b440a6867b0cfa27d42658f9d010e2fe438f4f9d9f3a4b4438f808d0602355a7ced4e7060a471a157d527055d31ae048808b0682315a157c14d18d63f540de8571055d3bce48783b098d70abc7e382af029a3f542b8840b0c564fa4a738cf90ad64f3c3404bfd84ba532a157d527055d1a062b5856f0e2d0abe0a68fd51de65444340801b067e4e347b68633055e02440de94c10faa34ec8fa8c6a8d033f54779814d0cae3e7404886810d2206f412387d524e24f3c3928731093a2ff2938c14d1de63e7434886811faa544404580910cae1f5419b8719093a12ec12e920d17fb2da45fe926394a62d62808c5d116d53e767408fd5029a5444a6193e90c761a8ca0a8c318c5630c45f54efb8a8a52a2157c013055e0ecc1d2830b0e62132c3b24c5798ae0eca17fc2ff05f61c62779c14d1faa0254a65856b0ade1c5c3999299012a024c40393c90c66498a0a6c63b02993ac68088b5e9cdf1afc40c4715855a1e043b4414daa4e0532274c16b09d118be38a87fa861b12a45ec414d829a18bc4018fd50da61b44047816b0c6e14e4367809501260c34971923f114e510261fd5cd160918be61f833f101218bc67c4e6b812a024c20f4cf9867e190c5f592e305530aa41d84c3f861a05349e495111012545c04744e9aaee3bea1d2ca93010e30fc38c414d9faa33e41868fd52a220e9400d833f271a3db40a68bf909d21cc42658a730e4205a40ff92b7076113a61868fd5074a0cfc9c6814d17f21c64043840d02d213a25fcc30b0fa913a67ea830d074a0cfc9c6814d07d608fc12b81ff07620ed49be8ba5167239bc57843a5aa220e942d693c12986022c7e3841e874b54445fc8809074a18dc3228e6b29861184274830b060e1c82735c3a31f8e3bcc95d808b1ab12fe65df85ad10120e9432286371de6118419b430daa4e0c325dfc03f00821c72186cfd50ae20c32529cb83173a49c45c6457199c620b224dc015002626ea186cfd5061a169c529864325c615c426485e70be218047588bbf093515c632185a70ae21b3c77d8bbe8ae32fac32185a7048e3db477d833f257e15c49a693db27220cda5dfc6d10da626ea2b8c809067e4d349f5430d9faa0c342b888050da21b4c047816b23462faa2b8cfd5061a025404985710e62028c3e392cb047e4cbc25f864517d64c040f594fb1882202431b938306820ce47ce8bbf08da2fe45af8b6f15aa16d407e8e6a97f32d645c18b69166652f45828bf9159d4df65998b9d297a2bac737c31d147515c61868a5309373f5412380950126190c5f5849b29f6202419f8341257e566c26293a10ae12f2ea028b5e866f1c7438b83090fa90c367ea8cf917963f545f5824729f6202495f830d0e6212ec737430d848e3f545f594fb10124afc19f864314a64b8c24d937d27221c443868461066e0a9418682dd105d4e465f594fb048e11ac3188c3109d14df61238fd517d653ec40492bf14a62f2c737849d17062d645ce8b472b822e32914cdfd1c2934ee38c825b03fe533c9684c6b8e4229cc0ff94ce9797294c7ea8733179631ac36886d30d9e190ca21859b1df6010401d850098d72f2c7ea873317d653ec4048247257e12ec635871d04b20cda123c64325c62fac3228bc7055a091a5e5cfd5179633e6367811f0c863bea5e5cfd50e66294c322864317d6126ca7d8809067e0d0419c92291de62f2c635cbeb08c218c438b8c310fa92f2e7ea873304ca0cdc2358259093a1c643ce8b3317962dac5c2939518d62e925e5cb8d17962d3c5a98b5f29ea34ec67c4bcb97062c145b48a23179531ae6358cf8979729a45d08b47206e198c67c8bcb13bd49c670a8b469de72f1c7794a938e3a2a4c38b4a539faa1b1c39292710b4e05c4404834113764d3438e871714a639bc12c85690a421f52938cfd50e4a1b1c93892cb012a48c4980532f8ad2159438b53018c864b8c90e52cb8e3215b438e52719faa49c474087250d8e2fac09f94fb09124afc4045271a4e23f5439286c70c862faca7d8809027e12549e98e6ea4e33f54936c72524631b1c9065229899600fc38e51eb870231328f1c63702d60e947d08808a39706bc36240f381e6447a8e3cd5701193e8636586cd011d355e1a08d569cdb0b6413182251f4239b414c519d96ca2d0c5c5913915cd455686d90d72aca2ffc4458de9150542ce170823aa08f2d7c5b791eb1615379e1c38de6a017062c2274fd58c76030a7e8c6c9055a1e143b648498c2a380427dc74f103104fe37b82e10de504060488093208d030e080813f0d1e030c27d95e31031208620788428187040409f868f01861a3c41f8e811086) (ReplayFast.packedGroup 6 0x1a3c5b4806b1b762e7403582bd0cae0b9c7528dc1101a26f46b985d5138e260ca3985d1229a26fc6548cd9138a30745c18b95171a31b47f6862b10a616da15ed0ef00d71a4c31f806b0f860af47ea934f0e560c1c17e8d310e3e10e42768dc6857b01ac347863f071a107430c8c310056376431f8b4f16262ca45b395af15f60edc40883ed22d626fc4de90e9158a34945e68aeb009a381c1b78325057937661c6868f0c7e30c401582e70cae20444de8d7314462aa45998b95163a17541f68103272518665cf868f27460e3603586950d260e3439186c7074a4d3a1c6c06b2b5e01ac1c694951d9a186458e8b8d16662e7c582901515d5223e5b68afb202a2b8230ccdd9064a096430c949f071e50f230cc7c304760b843fc438d8d1e01ac349888f0c7e0e3430c94e29b13454c57d461980a61a3c31f86190d2a4ec47864d3b96ba2c9c5888b5515f2405456f488f8e5e4f22186ce8b157101ae1868d3b173a3a9431f830d0ae23f54347865717062da45998b8d163a223c6c48f9d00d5362658e8b33160a4f045758e7f1f522b3a447cb8d0d1e2da431f8571163a2aa45348a231faa0b9c3498657168e223c575831d27822c141f691471c7a1dc46c4882ea7830c741db821926220fac9745147936226e447e8d7710ca0dc41b791330ba23844081824109462eda7cbc3b714753a9631f8b589a7718fc7ea86950d261c9436383a525d1223e39993c8861b2e7c347830d16d114568988583208a44742528d3a861b0c3475286db0a2a0d1431f82e70cae2d644068a6915522e0c5998b95137a271c6b989830baa17446fa9131095e12b440689c7130626f46b98e79020a040c5da888f125a036c65f945309053a963478b690c7e195c28a880d138e260ca3989bd1ae6271460e89bf19520b9c5ac8cd90ba217548a68b9d17062ccc5ca8b8d226231b47f6862b895a041408195ad150e1dd4108c211184d14565cf830d0a2a1f443478657101a26f45e68d7316d22ccc58e85d10baa127407a876527820fb47ed836f047e1c84402944101be18ac0634d3ba82a1aca319d409162d145620a83390c6633d40b59444861b2e7c3478b690a2a0c3431f8b590cae20344df89bd138e32a46b9898319b217448a69473179a2ccc5ca8b1d114f12bc256835e8a2b195c347880d138e260ca3989bd1ae60c345c18b6916662e542e884af0d1e2da4534839505ce20c431184eb916a451c041430d973e14543e894c30c7e1a3c34a86930cae0c3439391b90d8e08fc12c825b15260e3440793c1114e26f45e68d731f2e202427584e7017202fc1b7814728ce4f82186c657101a271c4c1947316b22e0c582880d139221944de8d73137e349465482e7144629a45b48b33171a2c7471191090ba20edc109821b1fda380c5ee843b21b22ed4068830c8a2b530c69d8515173d34ee20a86330d2a1a4c3938d3b114e0d04a4146358e6a3a9228ac6570d1e20344de8d73082a1f44a6186950d26145469d88a71aae0c0438f849d0ba22da228ad4c30fa2105431f941108da14543198735288a05aca66911e8a2b18cc4028341067e023425d94590e4218d428a830125c60ebaa61c657173e40e64069039138d52f66fc8b8e987753d45ad42af855e2712618c415186118ce403863318764f02a58cb81168237d45b154ab824a29e209dc44b0276111aa54cd4508955226a448636a947105c423517d8c1a45f2a4fc2592937013414954958e5a107264dcc9b15014b3603292cca9270e3c14852ff8e824bfa7a9cf53088952262b2846113b150b6acb942c9d930e0c76451b7845646da94dc41525354fae248872727d5520e36388089f2f1c9c6de91b903ee1c9c36391b91f2e4b9aa3ec1c71fb951763f08434a8b35104a2454538a5a1aaaa24c4bb08d5511640494418da21b4c046543d8e6a0a428e1c411238550e6a418b0ea85b06d4423506b846641aa0b3c1670c6d04fe364813e84531b3411486f4a82f1054423541583924022645cc8b09c9504e2098088936f1bb44db5087812606d44ec863700361b442309086a04f15f481353c98fa2096438c93c90e3d50264c78b2c82671b4409953eb8d8e04fc72d4c3d83b630f29f4cd33168d043eadc810ea7c7073c21853db81ca047a9eac33927e60f4416983b0a79f0fb4aa492fca7971f3c74453c98da2132a9e3c6930d2a00529d8c18f03d53ed6ad2835c8687006400d83431f692aae9ee8419010e2aaa9d3c0e10b954e861248fb2a737183c700539990ba2f8a9c8c419107a06d431b953713b14e0e5988abf16522c949388adaa6fb529c58d53378c16334a980c6931a7d4afe5ca8b4716d22bac9388acea56f1e746744bf98e562fe294cc0a724e3129ca7551c78d2a453a8a8c7c922a13bee2658a92892b30bc821823500ea1252623d32f08c22a4a533cfd51df626da442cc4714cd00fe020803f011a2efc38f86cf0fa915c607988850ae13ec6a95896097f31eec968457181e63f542b8868f0d262fe439892711f62471a938c01b0026132c8fac7d10ec9471e07985711faa1a4c6dc8015218b02140208fbb98b2272a5fcc0f30ae21a4c7ea8d3b17f23ec66dc80109f3b0e0452f4d3b8da60cfc00993bd0fa234ea7cbc25920852fe607985710d263f545fc8db9882a4ba25fcc015023e2efa453c7d1011a12ec7d7457181e6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x26fc4de8d25179a2c7461882091c4608c44844c3183fa3c5c61a48a783fa40542e6863f208200ac17388310c4620344df89bd19522f346b98cd9229a34bc4538aad172e2c7c4c78f05218a1742453c62310620b9c31f85cd202a07f4820802b1a5e20344e389832a82188c173863f0b9a40540fe904100d600bc01588311a5e30c473f880d137a35cc8a689bf195233645e688a70cca198404188b51e0b19841f6835f000a2f92287c4770a1d229e311883105ce18fc2e6901503fa00ac40689bd1ae645344df8ca919b22f344534e7f901a26f46b9914d139221945e689c51eae26fc6548aa516362e2c7f683ed1c66263c1b88acd047e04140818be50ba238a42bd84a30ab240ec3f58b4515d20c3c026837d052d38a666c8e29176934be40689bd1ae645344df8ca919b22f344e28c1d17022a7458b8e7f0ba2403c636957a986320344df8ca919b2272443289c7130626f46b98bcd1a4a007c6978c311e0a02745408e0b15093c163308665101a26f46b9914d137e32a466c8083176a22d47828fbb16013c1640689c910ca26f45e689c51eae26fc69283bf1c0e385c84d824f131d30c68a685cd28e6229e2e888a7186134be40689bd1ae645344df8ca919b227244328bcd138a30746928a9d162e2dfc57f8e7f077e0fb43808d2f0fbe550a00fcaa517022c6c58183ed131e48941db83bf1e0a2f9400f85d09f770fb47dd5041a0822e7c03594170f3a41048a38b9d101a26f46b9914d138a3d5c820839505ce20c431191571706199433090b0a28f40540fe880d137a35cc4df8ca919b2271c4c18bcd138a307403594170f3a410417385d50ba251cc5ca92251d5651ba865c06b108d07f631f915300d607f471ac7c3107d07f631f90cb202a01ac0178b5d03fa2d6431f8b112bce149457c820925e52aae40a89c5137a30745e688a106bd07f631f8b5d202a432c588806b005e108c5a991470cc22a441738a510cca22044368b5714161734048809516aa20345ac89c5137a1f346cb8bcd2b2251a4a4e8e3306be263caba804708a238d411f84d1167601348b4884705fa0c0c55593f105261dbc1be878b03fa08ea8b4cdc526b1451e31f914722a72c9c7e38ea4a28f432c80a863f16ae2d742e682e708460e32865c63f20822d62862c4ad095e479a80ac7d1202301ac41f4fbb937e272465488651fda38a6923869497cb19843328811137e26f44e48ca9120e2f346b9886519b2453492389a310ee2ed447c88b102b61a4c1b782c11c66272c70142c1877210bc160839a939721dc4498811137e349465480611cee42ac06d81f11c0d1a564d1900917ba0ee421746939022272443289c51eae26fc6548b1f16323fb45ee8e170eea309a347c3b917b918ae00c86d10e4216b42308e288c331b1c97543a9863a45a2035c63f0d261a5403593c7010a0044009804107523eec7ea44eb8e4a1b1c5494009901a34cc4df89c5137a271c73d8ca9183a35cc4c18c5128a616dc2ea85d11cf2434c3578105095e05ec45e862b049a00221d4c06b0d261a5430c80a717ca464431f86930d2a222c347933300264f1c0088951122a00c432b89cb003a56bc5418811137e26f468e8ca91a4a35cc88485d50ba2040c25784ad09d602946e083a92ac913ae40889bd179a4e144e389831062188c1af83f509d5272e31f86930d2a222c347933300264f1c0088951122a00c432b880d137e26f46548d730baa17444e580a51b82348cab28a83221218aa4e5d3c70d2a1a4c00880130c7e222c4068951122a1a3c9998657137a35cc2ea85d1095e12b44e589c713062f34018913106be0d7431595650f065512315c103095e12b40828bbb101a271460e89bf19523fb431587a30e05186603586189c3f0214429cc59278918669e386950d261456008801321890c96367873322a101ae0358fc706490e3630c8b4e864b01ac1c68853064a14526ecc78329fe149228ac63f0cae01ac820868f005620344e38983137a35cc4df82e71bb200e428a8b2d16522cc42ea8e79020a12bc9578ca915ea442445e86ae8a2b376431188310c7e195c34782e700d64104015880d137a35cc4e3898328e630c45e68515144e2dac5cb9471095e12b49c245158072188c418863f0cae1a3c173806b208200ac40689bd1ae6271c4c19473186227244328bcd138a30747ab89bf1a4a347470f8b67141e2d8c89883ed06de0dc4a3c86ff0a2a37ac59e8a0f076e0d241a5843b27ea02b4949874116c9387e01c8623106218fc32b868f05ce01ac820802b101a26f46b989c7130651cc6188bcd137e32a466c8e7f114e20344e389830cae44c44de8d730baa26fc6548cd9139221945e68d2505ce0fb41b78103020a007c9578b02803f00e41db9079222e007c70f909a9cff00e44538b809bb3188c418863f0cae1a3c173806b208200ac40689bd1ae6271c4c19473186227244328bcd138a30744df8d25202217445b38a0f14aa2d8c59483ed06de44c41278dd91bd74abc57d4dd987da10ec83c909b0f421c02618ca4516362c4c2e885d5095e432a429c06b20821a3c31f832500560b9c32b8b4f16ae18665888a91141651a440a89bd179a35cc1b78371049e040c0828dea871b1f3497b432580d61b3c3e683250606191495d4325a3fe01aa15ec3b91fb901ae31f806b057a43bc7ea42bd973e) (ReplayFast.packedGroup 6 0x6bc73286cf1116272e3c1956f136e2a3a445c6cf0c7e2c445938811137a2f34ac8898f047e1c8438c84cb09e213d439a81452b0e34ec1ab95a71771215640689bd1ae602a44df8ca919b22f340d5836f1556094437f8f050ba1053e9ec814e83570fb41fa90b081bb2cb40d580dd1a5d0b066548cd9154a2cc458d94a5171632a492389071fda0b0423b85b485830dc40818855029a22c40ad82c0872f14245058a9116a62c9c5ab8b1107da20544df89bd179a0dbcaba837104a2040c1c68a870cc20e5c22b846d20421d865aa862b08e22cea274cfb506ba222c00880132322029c052801d122a00c44a8880d137e26f44e48ca9179a35cc43292471c66263c1b880a92a9e09440818aab139613a2080cd2921aa040420b94a302d25304123808b0ec2355a6c7c06b108510767408088869f0d3c54f414d90ea380c428814d0206460206ec25106dd022620e80891b762e72044cb690c7e043c044806b083a1f6c06e8821005620344e28c1d278a15244de8bcd172a210c1f58aa9144620fc3ce88a1270933e68ee8fcc98630b4c15c441d883a2e7a316c23106fa0d8220ec0890c7e043c035862d16b2288c5348aa917062da45998b9d172a56bc20e8811160a26fc4de8d1d195234945e68d73221202a4a938b1d1862263c7188b8d04a24f5a618d5552b5e57944018843272220fa316c0890c7e2d645118a6915522e0c5b48b33172a20444df89bd139232a45e68d7310ca553c054862d163a0fb45558e3306de0d7c17b924709d200144e540a9895e02a2316c395102226f45e68b9516662e0c41886230c5a2f0612883f506dd18b64de8d732a9e2aa453490b08843455c66c87e70fca492c8044089821e01ac04488431a7e18b215ed1dd0d2907ce104826c82af00e401a85d714a902260358f63173a2e7c0448b32829b23e45ec81031439022621081f300d6043c7b193cb01123a9461883ed102226f45e6898f047e055c3ce8a4f170620444de8bcd131e272443289c51eae26fc6548197248e0af2044c6c70022004c044814d0f3a1c9c5e04c3188422c720abc6190b5a043c035884702ae421a0f9c06b1ec62e745cf863f084201ac9e58f63021e07cc5ac93c5032e29a45548b8316d22c745998b8d07da20444df89c5137a27246548f571b2e2f346b988651fda0dbc4729247047e13a46188b47057a013439a837d05b10af659983ed14d2288c575959d2026091415e44e987da0bdc8618e2883e718fc03593cb021e13a45828b1d16660edca628735166620444df8d25139221944de8bcd03e62c744728e232a860dbc0268209061e4942529c039006a403c52a44e996664f140cb81f316b22e0c5998b05102227146cb90f9139221944df8ca913462da458e8a53171a2d1caa184a31fda0c547144421884213a263cc1d11581293e394923089d313a420b810f1f7601ac7b18b9d202201ac7b184e9082e33e463c863f021e2d646c78b8d173e0d141f58395101a26fc4e289c919523d5c4329157149e15245118a6917062ccc5759065248e46ec3ba90149b1f2e7c808806b1ec613a420b8cf918f218fc1f58b5916d220346c789bf138a26f46548f57179a35cc5c18b052a9e453488494c516662bacace836f078209147ee501180d63d8c8088b9ca02b41dc1e38311085d40465cf8b8d20220d140358f6309d2105c67c8c790c7e0fac5ac880d139221944df8ca91a3a0e545118aa916662bac92390131fda0f1c3ba82cb0dc140460358f6309d2105c67c8c790c7e043c5ac8b8d101a272443289bd179a26fc6548d1d07d6293c2a48b69298a2ccc5758b05248e48941e0906105ee2f2263cc10f00d618fc39a92d1014604cc25f8de3100618ac63c4fbb8f9e4f1277dc0c9012d399e24e92629bc71b4c12b92ca9ab711f465f4cf98c7e2d64a088e67171930d623c8e1a9783004c5e044e980d6211c3e784e90b5a16bc087957302d233e46354c31a2ae356c70a89d109462da2274c06b108e1f3c274879d072a3d8c31f810f1062188c618816919ea2fac15f8b9d28222d645cf8027101a39dc4e28f571706455c89a8b0501b24a2a618c7cf2ae52f0636390d5014a464400a8bff1df6007440685830e52271486b8f57207527665a5847d1721253e5a98bc116fd043e035863f021e3f54484c7d1107d043e08787cd2021043e0878b9e914f0064ac9467f8d8e4922157c5a70c7e00bc5ab881121d226f456f8bcd06e203d464785eb099a180c2798297052642741c7410f80d638d4157810e8c57378c6e29169209a13f2157c7cd107d07f657b8e151601043e48481fd00d6043c10e41ab962e0fb4596410f83fa169c4848091012a01ac31f92570fa243bc183862b021e276464785eb276a1274260862103560abc40641ab8d8e055c4049373035651ea0fec1fd16d1143e026867e83fb01ac71a88a703fa37046188b3283fb01ac71a88a703fa2cd47e38b9c83fb18fc2e6901503fa2424015806b1c6a20344de8d73229a26fc6548cd9179a271460e89c7114e0b9c3118c350f9a3f1c5988b2d15122cbc7f68c6d108e0fac7dd866510b6253c1b886650b9e040c382850f17753eee4de8d73229a26fc6548cd9001130d60358b330822210a484c06b082a210a453c8a7121230c6364878328aa2faa484c63f0b9a4054820802b114e01ac0178423101a)) (q (ReplayFast.packedGroup 6 0x6e422b8c8f0db6127426089d924522d2a09bc02b173d0406015810f00d604045cf4135a7323ae2036c6c70e461c5a015c21d1b8200ac00f806b026e01b409a4137a55a4f747af4135843a3704015801f00d6024c2d3863f02e20b6464785e701ea04d4453860328d607ec09f4135803e01ac2d3802b043a0b642f38c8f01ea043c0b882bd1b8230a431f8239026a04dc0858fa1011e146c5de91e308da26dc4088e6d137a2f3473d8c4885b3169c2b6856523c63d7a15ec4c90f9e4dc210ec02b00d634a410e42af876e0e6a10ec2af0056007c0358c29043a0abc0158093003e169c03582bd047212f48a592b8847318fc3108238857b00ac00f82bd0c0636a215ec02b003e20344e289bd1b2e2f3415e83eb05b23bd464742d98c7e01ac6148e66857b00ac00f806b18520abc40689c5183a1d2c41085a7021e3d7c3ce856d172a1c0c64785e71d7208fc09a813705b22baa157d301005504fe40789c717d6190c68993d529bd00ae1cb806b021e007c2d38089005610640178d8f1b0e06e464785eb17d61334273813f00d6007c2d3810f01120e5c0158d8f1b0e10640dc8c8f099a13d424e8413101e272443282af0f3a059c27442af80d6043c00f85a70112363c20c839717d61e2c83d8263055e104c0158d870372323c26684f50bd606d431188310c7e17340cb8d7b005e0fac24e82bf09e60af4a1a8e9727fd0af640789c71a2622944e488651306271460e8ced137e34941c793a9275613a493282d90f421e8caa0814f281e216c4bc86790d561f8467c8fdd077e2bd2157c01f00d6169c08780891b1e06e420983970056361c20c8c8f099a13d431f880f138e344c45289c910ca26f45e689c5183a35ec24e83eb032e2a445288b5316222d5c5938b5b16aa10741578ac305ee1e84508830f057a2ed206ed46901b9059e2d394351f721d7c0b389ba89eb043492244e989d23274a5293aa89d3327458d449b956e2e0220ec70116ad106600f942b072f01ac00f810f0b4e02246c782c18b4e06e40da9489191d0226008849a8057169c5f5878b055a0f5c91f8bd700563e0c4dd402b882e4ef400a89ba803f01ac044841d02a2022420e806b0c7e007c015810f0d9e0b047b990d51b0e0fac3e28b210c7e2d746bd8ba308ae18cc5848b370d9e10641cb445793962e4220cc3b71a4a0d2c5588a7107190e5e47d8919131e445c11f8aef0e324bd4390438d9952349468485b485833dcc3e29412852b07fc12e401f80d6022420e801f02a31f2c7e38e8881bb2d4c5938af921fe2b0a00fc01f083a2c4c044806b01ba37043648b29102226fc4de8d25179a263c11f8151005e0a542928afb0357082470341519ee61f146c3861881bb007c5b2806b011210745b1810f266618fc6bd8b6b101a26f45e680dd16ce00bc5898b4f1f8e2ca49fa8dea81bb2c4c7b987c50d9e104c6c38b29131e08fc390871909961cd4319888e803f02240358d7b083a18fc087838d0f3a1f14017801f1b821b243c185251f221bcc135846d23561224408876d09d226fc4e28197195230742da8b571d560e5a00fc0891f8e02240358d7b071a1f1420e841914a600bc3ce88310c4620344df8ca919b226f46b989c5183a3d5c4e480dd2a9e06ac00f8a89166a2cc459780a91d562284381825118463fb40a8401f901a26fc6548cd901ba06ac4de8d732a9e27244328bcd1a4a0fb44c789a310aa007c12582c0803f2e5c73f801e835720344de8d732a9e2f344e28c1d150a2c6c58680a9114206ac79844198c7e20344e28c1d0f8a1e745058a9114a22c445ab8701095e2aac7e38b26871b1074044810f00d6432c6c3838d08ae00bc26884190d922a3a20cc63f011201ac6bd880d138a365c20e802f1f8e043c8e88d2f07d620c431180dd08322cd45988b2f118e2c94874862b15b5106631188310c7e1074044806b1f8e35ec06e810f08324744732880d137e32a44458cd9139221944de8d73179a27146cb8ced14a600bc69781971b0e0fac92389a309ea0dbc42a8760911730049ff4761821e10640cb8b97195233646928623058207bc1259313003d037640689bd179a03745c044f5962e2c6c58f8b190152231c7f69009161e18ac8b48ad9008654ba22bc41d0112043c36784570f062a3c4db956c88af02241c6806b21963f1c087841d083206bc7328d8707d61b3c0cb8fc708ae2cb4597880d137e26f46548bcd1ae60dbc27a8d828c67569ca1a44f59512280c524836f06e2306c11f8103157e1c8424e84cb09e213d42e88735028a198456d80c9048209145f885b888af1b3c40889bd179a390440889c910ca26f46b98bcd138a3d5c367806b1f8e35ec31184570c66263c1b8823f02061c8424e84cb0ba21cd45f28f2f048a0bdc2198aed0d271aa43f54633902226f45e681970c4618cc6c58c588c6720444df8ca916323fb458f89c910ca268c4de8d7302ae491c66c89c51b2e33b424e84cb0ba2175c70a87350cc203f40818ad920122f94349914288af20444df8ca9137a2f3458b86331c6608fc5648721099613c427a8c0102890e36035808921963f1c087841d083247446978509032e361c1f58d7b0c7e282c5488b53164e2c44445802f09a22d5c40a89bf137a2f344c783712aea09441278103071a2a1c3308c2308ae11b483887609a5f569c31b488b8832) (ReplayFast.packedGroup 6 0x12f469183df0a7a01dc1168cb1271246344028329153e1cd41318309060e211c131810986120c0495d93c2807b04b40949375021604342c484bd007a12e42d492b9025a042422f8749059204a49ba8589021612f401e84b90b5227641ef810d009a294c6ff86a106465402529c0950ac2098c27f8cb1090a01da4ecc3df0bce20bc34285e38a8e19522c4c38301ce07846b64129825a0e0c02685891e1a045409489d88593007c1644589870606e40ed83df089114f624284d18a7e13fa25ec22306760f7c9c4445f821204b41c1804d08be024c08681db2bc24a2425e801b156512f6096838308be076c6b680e7021a0424026809323e201bc116853f00ed117e096838308be2aac2688dff097a1622268c12d155604241c1804d06462a7c14b822309a2042c25c85e30bca26ea22fc109025a0e0c02680e901be039c094853d28d6117c28184b9022914f600d822323ae36740098115097a2aba22fd46b090a4c5c03b8329177904260968383009a1cd47e28359021237fc25f8aab0a0a140c07480df28d6158c244845f1a7a0452084c735070601347e2812d021206e40ed808b1ada12ec07385050a0614f4098d317236a01da096c12d01260f7c098412d870604b4301858993b204521acc25906460a5a098c12d06b21cd41c1804d1f8a04c41b48ab71bfe04240dc808b2652111425d82750e3912662c4850080131964004428d8cb20a321acc383025a0d641ef836886b30e0c096860317ca294c98b8dad067a04540dc8c3d050a0d6424c4be5900a36b2529c22314a600f4301812d070601341ef8dad100e04540dc8c3d050a0d649bb4a53825a294a24cc603044608c409681310c1a0e0c0269317177a0cbc5f285010932006408a81b908912f9630186130b36024c08a833d280d2ef66be8ab7812a02441918297010e1112555c383009a35b4282850303c214f4547d31726c601da1acc383009a0d6408584bd0972043401e8d9f1bfd13461318095012213421acc383009a2a3c19e833b00de04541ac81b903b61122547c3831b5913462688a7f80320452529c38313b30cf46d649cd86220fbc8a049cb8d8e1c9c379428d937e26f44e38ca91ae6260c2da89e90d5611b414649798ac615bc36248c78b4616944e648a780e2396a0a5c0eb0702183c0c7814a911f092461b488b8d4e2dbc7f28eae90e325c4481949c90df25846548d9712fa13943c2d2970d691e065af82bd0f0a1e045be4785974a108c5788b5f17260af45a686a701de1e1442ac9610b6a2d7a3c2cf810d9e3d5c6cb8be31c2a1e7424e87690ece1c84ad394bb0a4250d4042478195e22d345c98ba50f02160c2da8e7b206625846548ba716de3d5c6cb897d17c638548348eb70f3a127456a86570c0a33fc2f3874f10064d04a5c87688f031d7c5c447619cf62e9a3afc82f0e1b193480346e5871245fa34ad2af174119966888dc10c7e3f545af921719c650121f9cb3915aa074407e8ab514ea28bcad78ba50e1a19e45918e3307e63a2c47d890111fa032433086651a3a344c4928983123604942eb8a2925fa10c44408bb515e20ed40bf886d06fe1a54025836924ea135c10482310dca2e4a386d1a50cf318fc07944a984a62334468884d0106198425485d08c67007c58a462b8bce17b434b8699017e00f46ff87cd14fd18663e587c50999146e36487850df208cc1158fab09eb14e403b44e9ab1e4ce222bd34d0be11076917834a8833553c5b74397833a44121c7d22115d50b6692a8b468583007c9e142bd96be55a45c942398f023dc43fc421d84661bd20b3c01527990546394919e827f2af46f68af2826f508c7c9401f8c76007a087c6c726e5040640889bf137a34746548d251ae64b548848fed0152553c70d406b83b650da017c7331c9500aea14941e80531184265401f8c7e007c7ea806b107e210c3e2802b005e0b04014402f8e4a1b1c6df864300ca3612014c02b005218fc00f8fd500d634fc7b1802f100e16b42d7808b1882190c08794430b364af4080410f97d60f9487641018c7e007c7ea806b107e1f14421802b1ec6471c01785af0b5a022c0148c4116b215c458e8b3300a607bc40181af03720fac5f58645057e03c4ae2838b028a205c38e823f02022e3c9df8f97160104064c788fb11fe240447e8ca919da249448d8cd91fda16d464d8157248e380c23b847d17b2302457b402f80d6007c421802b036a471c01483eb0c7e3f5441f87c50f3a34fc7b18571021e21c49c8863717d6542c6e283e5105e1dc40178917257900be5ac8b331706040430d88190e6621bc5c78b65005e2b2a080c38106d203247d885b6805718fc00f8fd500d620fc3e28d3f021e4f12014c63f003e15c424e806b1ba6210c7ea883f0f8a3114160870d103206d4a448d3f0b5a132c83f802909da2c740158b82805f342c573402b959e2ccc7278b6880532d3c58888c90052564200fc10100d604dc0a88137020200ac5c3801f021e01ac86a8b210c7e2d740178c8f24fa04340dc852115a63d7c7e38167166e469c584402f964204fc01790d50c7e2d742d38dd3166e0fb410e95e71f222c2427a90a715a508765908dd3166e0fb424e813f173243546bd8ba30c7e2d742d38b91107e1e74380899d18ea38545a584f509722b4c0b393ac827f43546bd8ba30c7e2d747b987c50d9e))) (q (q (ReplayFast.packedGroup 6 0x125466e8f0c996752349a38f5b01e6400c009801500222754020803b1e0a476435090db19664ccc30094b49eb7435c00a801300223c247fe933321b64c2c5ff8f5b2322181c69892989eb74c2c5ff8ffd21b6004400980151e124ccc86b80410cc647e4798c0a70e56417c9e24f098bee3c22786c6a1246d3c163088f049e13167c7c54f058e8646b277bc2312ac93bce41293469d531b249e24ea58a1a189273fc071055a4aea736ca2d2789399e8bd89729377169c4dd4e598d4e04b400f8011002600540208e59281603cca464e59802a004c008801f268e02941fc865721aa20444de8c9f291a20ec67793c52a8e059a727c3f906e220ec07a86571eb63272720c4a725563522716c5fb098217ba714c9e30ac614122cbc4390b2e4cf22f2c5e503762a4a712cb4d15ee2c942d986a715823e3c0798b3f0cba481a647c02f191e388e4128b929bd703542db4c8f9daa37ac23e8c8f0b6a2b54654865d212537ae8478dd3904a2d32647c47d0b0616d44b08ca91b2e25f48348c8f15e1371e363901d1b8b38b438e4dc387be3c7a6dfc54306ce50a42e486549a172b546858b389b6b1b146d7c18f03cd36a606480e90b6e2d7a313c065032a1b543134d9f80ca065436a86f90c4f150c22d862700ed367654c801f1569184e30989909b070c742c1804503a21ad44bf898111ae3c547ab8e9909c61bfc88e45978b2e01d41984d5d904a2dca347c3bb0d1d34ee1748b32939b2cb45648e33162d253e02281d1114623f478a812525ba138c834905101ee114c7f749059a7634c430084631aae56bc3958cff0b9a53f46348d83139a2b945648dcb129e01146ae89611b2e2e0c48284e0939b273456a8825158d27364e68d8f9efe2d7a4e6c9cd16fa361e4138b14939b34444128a2f14ea2ad45788b23169a0af402285b512c225946548ced1b2e22a4432897d20d242f44e6831726fe409a6c1cabf165e2b6c5938d8320be2cca6c1c49d0982370c5924d7da3262e226aecb53129e16d269dc4631a76355e19c83d5105e346ca1481891de534eea7e872b18d234ec7ce95af1fca355c6ae8b63165a3a2c58b4d5d9aae3f947fd8b131d2a2c326abcfe715a934ee69d83811c4d34eea7e861b1a6134be1d883ab036a3562688d1a51cb2512a685ce8b1645132e1fc8b2a88c7118c115910288c7132c363872b1c96206c685845908c636f41aa88089a132af4a7c8b1289cf39641b744cb8d8e1cac5df833d1f7e342440c8d0b0996139c80c44cba64a132c688825d2595344617f8dc69a171b1c7e1806c9a131cac3638bbf0b563d22033c067024d323e32e8eb69557167c2f685e703762aaa557c5f7155e02d2624d2c906e130f65d08c37904a2dda154c33f05512fc67f38be59ff22c8a557caaf15652ef6a278076956717dc2cf8ab2956f17dc2cf9337209e20749cd873f0e660dfc05a8aaf156745cc6254aaf9556024c0dd8d5d26192aae088801901db194424b40b58b3e172c07680b50032312ca4c85ec94b7183c2d293a694a71dcc93749d996be134c15e8db48f23380452d8af08d471e2c6e7469d9aee3cb2317c9ef16f9184e49e8d7313dd16e630388188b131e34784451191e237b45af44bd81f203dc25e84e309e312842528bb6897b1f8438144b78a06141c2af853f0b35126622984b0890b1b843f391c9058a099c99d445fa32a2dc21adcb01240e2dfa188c68326410c0e41783d71b9d08ee60d8e252a250816399881a839710bc2188311039505060dd812c827716e45af413189761224280412980ee339c77b4109809a0e0c1ac832f26f62a7c04281db02120b7c2274109809a00f4197838326f62a7c12b810903b601dc035844f037206440a1410980e601d42c8823b091e1e443178500807b117c094807702120e0c02687351f8a0d6429f803d01be348c25d84850a0104a608487350275042622f81290c1a0e0c02684b7021213e42788141151e01dc06f813d196212f4acf813082830f7c1c181411b5a55fc19e8d230a7214f20a0c3df0706037c09e84bd1a460504191844506160c0c205841127861b5495d414181be12f4691813d07be0e0c0a0820506c220144038ff4840b126404987d700ea0a14222840d27862f1c28b82048283037c25e8d23027a0f7c00a85110a7a0d6c0a0453d900a201c235435b87be0e0c142844e8213117c094860d070601340848329064601dc01e80df097a348c29f84851d521404231835b10111266209844886b70d6c037403d87be00f41c1804d1b5a3e94abf833d03b61264691410988be00f41c1804d052e16246d68fa5069e201419c81db0a7a04222c4ca9f04460e0c026829707be04a409e8ab704c512de22f81290c1a184c3a38dbb1a36439429f86548933121400a84b7093114f609486030c260d3c04a8309060e04b4423445f807a0e0c07381e11f490d3e1c1804d069e0a5a09dc22d06522a7a094c03d1d92076c0268383028e037c07485891b5e0f7c25e8d23025204ec29e8077045a0ca454f93890e6a1d245298807059204b44ec86a0827712e425b812d8d3a007c3514129825200f40268383028e037c0748589097a348c76481db096e00541ef812d0822102c5f793c2825b01341c1803d028e037c0748589097a348c76481db096e005419183df027504a60268383007a051c06f80e90b12) (ReplayFast.packedGroup 6 0x435c93884d190a6029a25ec18d266603f40098011002a165c00e803b005e40d40538977094e11f470c864b12d225b468e8c1d0dbe1f74674420b802a004c008820b12ea12f4541837f103912f600a8013002200ec6ff8345097a436c1c4939b275d12f60c6933310321d243998bff014e03f425385d712da25c460e890319d23b841b8420b8026004400a8597003a12f4053818d26661344052831d03d646444a889150492145407e8103020a436c6c08a830b7e0dbc1f583f51082210c3ce86570e3e2a1c105888e8e3f25ac38345bf831a4ccc12488ff19da307413682192aca457c89c8bfe8a2b12f4053824909a202940098011002a165c00e818d26660c740f591910a2a24942ea865706e623fc47e8f571236210c41f83eb0f3a10cc3f581c122b91456124890106e513460f58e6d232107ae28a81eb097a029a0f5c18d2666145400f90030cb207ac5ff86a70b2e004c00a8011008200ec26889e30c2e182c2df90db13aa02946348c0f150513460c68515003e400c353812d002a004c00884d10b7e02944108bd08b7f145400f900303d62ffc30b90db031a241499944d1802a004c00881eb17fe1cf44bb874921ae1bf428a818d0d4e04b42cb801d107e210c3e983eb09a237242df85c90ca615e47e78e5b17de029496783b5063a10bc541904b12311346020803b09a24b6a28ac011002600542cb81eb17fe1c7c28a80a68e3f1cc401f4515a68e1bf400a8013002220944b784eb8c7e3f520f5c18d2666004c00880150b2e00740f580a709d639049a344eb8026004400a8597003a07ac0538583031a4ccc00f90030cb23a344f741eb897a07ac9a344bd802a14520f5c013002a00440f589d5023e20942bc8ca312dd07ae0098011002a165c00e804109d625dc2c1818d266616cc819896f003e03cc430418d8026004400a8041010a3c240c686010c0a07ac38f84bd09d61ccc4d48885278a0ce462c8861a91625ca25ec18d0e3e17f48c88013002200542cb801d0c022ffc2c1860521b63c244ea84bd12ea1cfc4bb847d182616d43b887750ee6259443788f7105e02941da83df1bda2a0a25ec18d0bfa4644009801500223c244ea80a70c0a436c3008bff0b2e00744a88915006201146c18249014a348c54180d71bf637bc8fd895b12c2082c6298bcd19da365c1b78271225612f238fc81b03d706342fe91910026004400a8597003a18045ff85830c0a436c78489d5102e07ac05281d10e3e21844ba8e4b0d6a2a0c490d13b12fd1c7e0088013002a165c0208085007e1c7c3e2957290c307ac052818d0bfa464430290db0c022ffc00980150022165c00e8d83014d07ae0c688170c0a18040088013002a3c241c2837b135212543649572831b20740098015002201046ff85ef10c21a148c88bf9014a3c244ea8657031a38041bf90db240e2a0a0c6c013002a00440208dff0bde218434291910b2e00745fc80a51f16169c7848657100e00ec86b831d18aa2a0c1c581eb028a0704490818c83d7064c078418d838207ac8c18e0b086606348d9897298ab2fe40528013002200542cb801d008237fc2f788610d0a46447c585a70cae3b5486d81d10d5e261c43292fd07d63ed45f6cbed19e92fe600a801100263c244ea80411bfe17bc43086852322195c2cb801d03ae349c40e881921b62a0c1c28dfb1bde435c654821912fa559439e8bd39d6e2ffa430c013002200549a38f8b0b4e47f22cbcbd32666004c00a8011008200ec2cb8bff1e0a2184052919117f2185c86d8a31268e007c482900297f3165c6868bfe97a7165c7348bfe8b2f2f4c9a392030b2d2f4e2cb84d310c20054009801117f23c240539333094e377c97d83b515062f4c4bb8cb321b64e6c86b8e2f04323152659c4d31c3203f44b68971183a240caaf8eed06e12f4e97d87370f1a206440d86070c1e396c328838b0656239a482c6591d29165e48280150026004465989770b2e1cac053874521ae275423e8861014a254401882612666129cac08973084a355c54149058b2e1cac7ea8ef32005165e00980150022165c482900319864d1c5e984d30b9a20a44b9917b2b16186c40c4cc3a3fa241600980150022010400f8fd501e6417c9e14597802a004c0088cb312ee275443080a521ae165c4b7801f1faa03cc4828973287e2a0a2cbc01500260044659897721ae275423e84d310c2330c2cb879d0b6a256c6298825268e2fe475c80a69987004c00a801121ae45ec4b98cc329fa2a0a661c861014a00540098011196625dca1f89d49967134c00a93c51b9a05b2430ccb310c22f4e130933290c332cc4308c691506007c8018013002a0044020803b17a62ffc782930b23b246444ea90db0cb2303a5e9ccb310c22fe40538085002a004c008803b1986435c9388bd321b5218604280150026004401d8cc321ae32cc5fc80a70492007c801874317fe3cc499984a70e0a21844ce80fd124a436c4f78de723213cc61308cb3810a005400980110076330c6598f0d9a462a0a661c745198532ce1a2934700260054a468f5b01e6400c6598f0d266619b479895650e6e4f1436484949e634ccc5ff8013002a00444ea8041180e3cc27afc72b20bd3c366598bff0026005400893471eb62754a4680f321ae0d1401d8dff1e1a25dc6f490db070e18149d74f0d8026005400880410e6e)) (q (ReplayFast.packedGroup 6 0x39ec23693c50f061b2404486f90a4601d411a40898f061b248864085803e400c00a801100262f4201fcfb7278900ee39486c70e3900c630f93c48013004c00a8011007e4d1c00f900317a200fc9a380150026004400f800913aa1944291865302de396c96b93c4801300540088013001225cc01f9347003e20a48014009802a00c49348a83001202940c690d501e2004c0088e77102203244df89bd195235cc2da803b12ee11f45ff83d527a2436c73c8e7103d100ee5418231012d00c600480a5031a4354078803f268e16cc0448013002a00440208951007624540188dff010a0d149e28c590286029c00e88111cee42644df89bd139239ec6f980d91a4a2f34432846d21b60dbc83c8251049e4e4c99991e12aca1e0c36486f30df21d041448bff275e34cc2ff919082871ed400f877d10823754417839f0c8103c60098015002200fc9a3801f20062f44078818d21aa0024052881113922194044842f0862067c01f93471cee05ec0e089bd179a26fc6928ca90192004c00a80110082254401d8915006237fc042836f06e23cbc9e280ad0232316486d80a70286093c1be8a8320f2082a078c18d21aa20444e48865137a2f344df8ca9007e4d1c73b80c90026005400880890082254448a8031010a05fc078836f06e24f140d380ad18b2029c128824f041742ac2ab855b193907a699985b1232103c61da80890012029400a82bf07820b1c541926908664f4486d81d11b9e4642044c03f268e03c499983eb001202940c690d50026005400880411bfe3e4c8c881e913aa2f9c66a808921b6195c73841e9801202940c690d5007e4d1c078933307d63e4c40889c7130646440f4842709b21aba0f4c03f268e007c0c690d5041603c499983eb1f2607a440889bf195246442da846d0b6e271c4c18d25002a004c008895100620d241c682092aca091c14e8ea90df10a7667387990f060f647cf4247802a004c0088805100e1be437b80890f1a1d0432b8bd30039082e0048fb483d32a0c0088bec81e3004c00a801107d603c44b993c5007e4d1c0098011002a063486a8811137a35cc4e28c1d0082021462c80a7027a173401f9347003e400c00a80130022254448a9191025a27a432c8845218a38e209ec6a3060503c600495a4807f0a744de8bcd193e271460e80f12322002401f80a7027a059c00a80130022209c733413d814a0fe40c690d5002a004c008895100621e7c0f48371104a069c64e87030aae173c1288674807f002409e803f278a0054009801100821b3c539403f9062107c01f80150026004438487d5104e25cc412824712dd00fe4188013002a004401f413d802600540088041010a165a078c18d21aa20344de8bcd027a20d4004836f278a00440098015104a25bc1058d73008202146778167097a029c37f8e590ba203c2105c833027b002409e818d21aa32840f4cecf014904f600a80130022195c331865d266625bc2d3808881e326ec99940098022004c00a800912de3f1c9e240099de6063486a880d010a004c00a8011008213444df8d251cda004c00a8011008200ec1058bff0b7e0e640f4803d03c2002454180c9027a03c41a585c3076a140c27f87470a8220ba0f4c807137a35cc4df8ca9003e400c7369191031a435400a80130022436c0f48f1300e6062c5f3940713aa37ec54145bf84162ffc4de8d73137e32a46ff801f200639b48c88013002a004402085bf21b63c4c9998c5f13aa37ec78645bf9bfe063486a80150026004401d8ec90706050c30684418192369a1ccc20b17fe26f46b989c5183a26fc6928085003e400c7369191002a004c0088951007624540e085e921b600f41c18a830012032409e834d1f160824999812d051e27a40978c61088212b46118e391089002600a80130022082c5ff803d150607844e28c1d1bfe39b48c8818d21aa254448a80310b7e25dc77f8009073227543a3933302024d7c00e45e9938e260c4de8d73003e400c8c88013002a00440208f132666357c95c45bf937a35cc4df8ca91bfe007c8018e6d2322004c00a801100821d0400490db03d23c4c0399333284a2a0c62f8dfb13a9002637e8dff003e400c73691910846063486a8015002600444a88915006200f41a781e11dfe0e6419789d52666002400e420b937a35cc4df8d251952007c8018e6d2322063486a8013002a0044020803b1bfe27bc99985bf21b633541c189d50b6e16d4064846d08fa050cab281e10bd2022432b8d3302ce0cbc39d820a8bd3200c2f48a830c960d241048ce70df1192e1da8ce7105d17a6403823128c516fe4de8d73003e400c736919113de4ccc26989bf1952063400a80130022045c2df89d50c4237ec7c585b70b6a2a0c40380c908fa3bdca3145bf9f9e4f122d8c013002a00440208dff0bf617a42f79003104a47b22cbd3c5097b1cbc38d429d831a203486a420b802a004c008803b010a0a5c1498377070608245418ebd21b506360c6934703d7004c008801526962094413896f1d0225ca0c6c1eb2322063400a8011003e082c30386150c2216c486d84bd068a375414e8013002a00444ea80d717fe4f1428a897708fa46bc7778df68a2b1cfc3c183031f210a768aa93c50d9231bc3c18809053a1db225ec1eb2322082c3088bff0c2a436c00980150022181c4ea818d266601040428a83097a) (q (ReplayFast.packedGroup 6 0xac05d8385079e36943b88547056e338c32a83eb081e063c227830f065e165c4ef8b7d15fa2dc45bc879f13c23f9479e8b3f132a48b414149e196f21e7c1cc89e11eae447459f8f3d1f522d846078ac693bf46542b880bb1b4a151c1e782b7081e0e144ef865d1fca3cf45f689950505277e05d8bfd022e15c40158ce31b4a151c1e782b707d6103c1c28655031e113c1978597188e277c1cc8b0b17d23cf45f689951725311e69a8dfb184720945854bfd9b4a151c1e782b7081e2ff44128ad497fb02ec6d28547079e0adc2078fa917f9300e57b8df515f52ff66d2882517da34b25dfc82517352ef61e68f0a87970eb41e5818900ed2eb61e78da5105a1e2415b4a9397362ce4578949d16451f5615a954c8013104c20880088f371b4426385e70d061792388c497175a022a2f2c5ed0bca179a387c6f50de608cc24980768ddf2ff400845af8d8e1c9c2bc45ad85c208da2bcc6811525151636787c50dde3162141cb9316fe19745b9413990522c42073c40d0755038e3e3808f8f920042046c40d0021021e1bb83df01c602340438789178e1e2c0f080e726360da4abf8339067a022c227844906460a141418f55011d02361ef8d1b031e3322043c0e3011a021c1ef801f0a8e04e40c993811cbd04e603b865506525402043c0e307be0ddc2a287291cbe15e419c8547151e01dc194844f088e04e40ed9401010e32c22bcc5450e520ddc1ef930506c11516071854505c208c4981454587be0ddc1b480e70a8e01dc19482990272113a071c3df06ee038c1ef83770a8a4e042a38a8f031e33240168e5e8a8b023499540e3867a36b41b080e305c2151c03b42918b5e16b404540eb8be217ac2608620811f1b3c0088c4723a90236047854701d5022e045808c81d70ddc7ec93171779023e04780eb067a0cec4028bbf100e0ddc6f085451e86397c2a3879b151e0b84074879b06520a64148805104b212eca248717265e1f5400f85268a8b0ddc24685451cbe1e6c54782e101d2300a047c3770e5e1cd4394808f0a8a03ac72f8a8f01d23dda047c5470af10236047808d002115e639487350e5e0cf419c833b06ee4c5c0758e5f0f3615e4547832901d2014465887110e1e14f45ff8c232aae149a611d401088d2ffe4038805003e149c7e4883e81d703ac5ff4c038a8a121c03b80511b452ffe1bb87fba582396a195c77d0f661cbc3fc832b0fee1b3c3b3853500ee1c5c32292a48eff1ecc367877f0ff614d43b34bf9879a10342254bed969a3be46094be996de3ac4601946c8f7f1efc3de801097a733ac0c48bc71f012f4636791749507209c4148b6f003e2d82539cac515c22cf45a78de916c928dea4d949293ab209c41489cf9672007c59546ef8dde1dba4e0c6990d2e00224ddc035006e0dca4d4c38319ed25de3a08d4c92eb391c66b8973802225be3448d2892d7103c4164137922a3e4c34281371bae4f744a8d5790b31245618188858c9e339a430cced1b2e3a644e084e090a71b243c186f30a86361241acb4915a23ea4576471b94f229f45588fa915191b163628a2d0c960ed409e8ded11ea32d44768bcd01ae0d143538f1b161e2c9438d8e331b96206240bc709161d1c6e5e681170b663c6c7198dcb103a0e2c3998fd50e1320a459f46c58c2228b46698117068a19d61c5881c8c97193c5f74467965645245714247904a2bf20c1c13d29fa18ec30f81831ff62bca0c1c77d0c9a193c31d882f1b9e0b6c16a864b0f6e1ee43d9861f0cea53dc40b81830eda148c00c801b08ce4fea0c1c77d0c9a193c31d882f1b9e0b6c16a864b0f6e1ecc3dc861f0cea53dc3a2874300221e741da8649027a28b440186d70d921b5423281830192511c1a588f311da23d460e8bcd196a4674a788c192ab9060e36a86d7048e28b487d86c503ba060c0d693fe8ceb1fcc737464b8ed62fa43fe84690b1e148a30fcdcf0efa20bc16a863b0f6a47142f4c7690ed6193436a85228b872d9459789cf163117069ee88410ade210a2dfce5b0b824bba2d8c47d1581165e5cd8557904a2dd2268c07500e2195225ece95159d0e6641d88250f3e2de2075c0eb178d00ae1cc802b0883007c33c439987aa20bc2a381430672005c1cc8bef00ee468405b92ce873301c40c98a3680570f54417854702860ce496c82d71cb601dc015819303f228da14ec547105d091e047808d011606320f5c33907aa07aa105c583206507ae9708f7483d317dc26087311dfa059e7ef89e282870ce41ea882f18de339c3cc8189285208ac67e40f1958e20a455e40a7961e2cf47458ac08083335c6d58e4d0319005678c909520d1004e3428136802307ac9a38013002a004402080091c3e029a052c34d069205fc1678d94807f33143708c97069a05fc167927e8063514c2da400980624d1c00490d7031a435440989c5137a30745e68eb9106a3052018c18d21aa204c4df8d251a3a00540098011007e25dc00490d700622a0c10c8e9d1dde0d22018c031031a435440789bd179a03c40c690d50012435c00880150026348c052949d12e60f5419c80971dae1102078c013007e002411b808587ca20ba01fc00921ae063486a80150026004401f89d5101a26fc4e28ca919da021412485b7019203c469183d5012e0294104826d063a3c7c0b340f180260054008803f13aa007c004818d21aa) (ReplayFast.packedGroup 6 0x123404547b78f6e1ee40084cf790ea42b48f04cefa0ba0f3c5918dc11ff533ae42a948299a71e8491e87e499872e4c5cd8c6515e132ce426847517b928de3a38a3698cb3a746328c1498ab0ce41d84c119006297e3b485690ed910de3e384369117200c2d485a70a771da43b7853b0a4521562d585a90115208e307838101d2051a3c0cbe316710bfe079861a82272c2c2d987db0d4e0bfc5a680f30e623e7430084c1009e044c714871685ff2c2c2d987db1672134c2c182ff19fe1ccc3928af1057a21547ab898d17421dc43c042ff8b06134c2d98b3900a22b54352897f12fa260446b8f151eae0bfc15e86e685ff2c2c59c87db0e4a1b1c00a8af1053305441bf82310f320a6417f8334802b0c744c68771002919961f98fe484773f5444540f381e64cdc5af40f38e92208c58589f5171216cc0798389070a206456a8b390c02035c5b7823b01fa34448b385711fc903ce2d98749104627d45c48c111faa03cc52f8664982316cc79e874910462c2c4fa8fe51f522fa2411c74906fe00ac59182051046182c7ea8ffa890b54243ba848493e70dfc4f94b418e1a192a4f9c6070c2a373c32783e52b5602122c8c34124cd107e79e805086b72e5c5a2920917150ade6118afc836b2de44128ba483470ec41d581b5083d04c629c92a481970adc2b8802b034604c43a2835b019616445b18c1107123ea41028b411702301c62a8b7e8b23032c2b8802b056e068c098835b0e8a27cc0158bfd0b222bec9038ac48b2300ac6598abb14622c2c40c861b0b222c12659c571181e2b1c4128be91032186c56785918efa1ed441787f70b224b8a5fecb291d962bd24f9d58b02611ab64298ba08a97214c5bb40cb8ae200ac15b81a302620d6c3a28265072a2be45938b512b162d3c5a98a9114a22b0c4648e7903a225a44b88d771032249c454890312fe186ca8981251c4248948c086ad09a6032c0258869115623e40ac854b0c490d6e1308d8f04c2486c5fe413384be04cc712425f95960d6c597413382664824583413388fa097c09992091669097e9048ad08267035c0e88da10b7504c612f81a3056e15c4015813102663ea490d89f319462c0c5838af71d5e2bea651cfa9243627cc1c48ca3151a29345038b4516922cfc5928b3d104a2d3486f8de5168631ac47d897d244a3b9435785810af6402448c8997135e1bc49af84271fba1dd47734ca3932a328c23e85b512b632a46b9897d196637d45ba9233172d32ce75b8b6a99472d945c78eaf1715311e4128ba093e72e045b18b41180e2dfc4f98b828267097c0d182b70ae200ac0998e51188e117a62ac8531705311e6238c55160e2bd457b920906b61cfc4298b0498ab37ec4b288f71bda0ed4417877118aa2d245ce8c1318de2e3a62acdfb195225f4903940c988f2b245688ac11d6e25fc69a8acf18322b2c4f9c73f205504ce098825f03460adc2b8802b182204cc6238abb158a2b4455f8ac721be20947578be915821d240158abb147229e44f98ac5026631541f58417082a00442a48acf10a62b2c64bc6f118d732a462b85b70ee23ccc1c646f191f625a4378938498af347465495ec98ab28e453c89f3158a00ac55d8133108621042b7879d025a065cacb885315963c8425784ad18aa0ed4606cc0d243d315673e80d1071a265c89f4c47992e2bec9038b2882672c0c5668c0f16cd04c612f81a3056e15c40158733040a20641c48c470c36315465181331082210c97487cf025a06dc098833f1e724e32098cc6b18ae1b4425d88070e3a3fd413e865525c6166c0988cb19cbe20ba099c417082a00443e78de325a634fc2b5856102664dc413e8dc90a01328e39987c51ede0c9436791ff037a028a64bcc0f1d2a2bd2608caff18222d8a62ac57117f9311e2b882050712097c0d182b7005627845fed431104a2bf45958b71240e2b1a4f0cd4113c22fd620b8415002127866a08bf484bf068c15b8571164e2d4412f89e10e66081440c83890c3620945af8d411ea22fd642192e917db1a6400849e18ae2068c15b8b2704be2d6c5ab8b5913c22cec5a88b53169e48cc7598df493c315c45a8882516be36ac7a8884310821f344e0425f96a63ea47288ac31d2a2d3a0d1c5710cae068c5a98b510cba19645af8b4f10863d446d58b588347195c15b85710056068c41f88430f3a0c2c1f58417002215243e78c290f96097c5c18feb13c22fb45fa8ac70cb22b125facfa91bca40142da847d167e196459e4bed92b625844b28c53179a35cc60b8f571b2e23dc5ce8acf1f523794599900502ae55ac8328b9506e254246a7935f20ea48424f0c11701ae37ec599895b12ca32a40e88bcd115221944be8b9d024226ec45289e084bf394490d95d312ca32a4454886512fa165c5ce8acf17062ccc12f81d1114a00d44f0c1a70866354c35a8a29058e2fd22cbcb0715762bfc57a86a515ed068e15b857100563f940d18b0b24362b546fd8ca912fa259447b8e51169a2b544ef8ded076a165c41749df97122ce43528ba48b2f1dc47288b4d0f1a304c5c941a38ae20adc01588251fca2bf45b886690cce2cac26581a316f2562c563907d076a1356417877d16ed068e2658e51167e2cac52c8a991426160c2cb8389158e035c0e8907d09aa340c1e1898708f2068a2cbcb3f165620744ca86051aba575456342b78ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x110e0588901124a1cac26780a70b861d0c3a2828109ee3e141da8a6b104e110a2b0cadd15c237d457444cf8b86029c058874512d6242c267841300221f0461485610ace45b42abc4f70efa4ad2267c5c301621d144b58bd51081100e05380b10e861cac3a2828116022b9c5a18b8b0492100c5c9826116ca129c6fa871f12e21e749514403850202c43958b8b0e8a2b9c12484cf06de0fac201882d1631133e14080b10e562e2c7348b7f0b862dcc3a18b4311f62404654892513de2e348418fcf26a5029e2e18281014e098474580b10e56029c13084cf173602c439585c30aad133e14080b10e8a1cac3a180a704c2133c5038c6b19ee29245448adb0492139c586842524a654e267bca0701621d1439580a704c21d0c1408cf715e22a4ca4e9253057a531a67bc3f9182a170c0588745104a2b8a635c5c3056d281e05382610b860adc14080b10e8a1cac3a180a704c2281c26744d791fe307467688fb1a3a135c56d4a0784c2170c05887450e122b8c4128af08e1323fc60e8ced11f6347426bc2491c5e08648ac84d70dc5133e5a18af715ba2c945a28b4d043209241fc91f318ca23ec3b88d25244d029e2e180b10e86029c9298817014e494c058872b0e8a0a042678ae716322d9459795831715133e053925301621cac3a2870916262bec5948ae1099e2d9a384c0a724a602c439585c30e122ec458d470981621d142e180a724a61c242538e2f10e32b8c4148ad888cf2bf42338b148e1326744928df4814f02c439587430e8a029c5a78b3b15be2d5c9059476814f1c240588743072a170c05381170e561d1414087db10e229345038b4315ee2b745468b25168a0924601c42508fe300c47988f5182e33b465a8e9d0b7a44248294c0388fe08644319075069a31ac06888d519ed21c605887430e561d1414088711de225b460e919c90e31c240588743072a1cac3a2847d0b6a256c4b08d731b2e055cab588711bea300c2128ae090e302c423e872b0e8a2c0c7918ae88e13170c058872b0e861d1414088710e122c445898b0f180e2c6a384ce9f0e1221c45d88c071b122ca25d8c82916e921c65738b19165e3bc44388b8a8bbf3f9c2e1c0b10e5613aa053c0b10e8a0e2c053881c861b209453940a781621d0c395874505022ec430d917b061a029c592430d8b86177c1868abb15862af455c943f157d0c3673c89691a4a4df49389383061a2b625d8c0b10e861cac3a2860724a62ec4757c5c11d5338d4731c7c317ab1ed427b4a7396e62cfc5718afd158e37a45a845df94e62bea21ec09301221f62063c0c7011504fe09f8b10816302c43ca8dd11cb6177c3f88e6304c2210441f87c3103610f417e812d0662032c2e045df81621df43ca8beb1cb637442ef80cb09ed1f0e42081bd107d177e2ef881b01621e546e88e6304c22f543e193871d5238d6008812d1c693aa668d818f00ca0e2c209844a8f87398c5ea80b10f2a1df46e880651a3610e43e1801117d63aa4421841709ed3aa60de8ea309ed2f565ea8c289d47062479283ad04060ae2731c0b10efa1e545f58c3c92bf2cfc6098b5084bf0a0c12f8b548d7f30dc5e545df81621e545f5877d005613de2ef8b1c89db3f9c221cb9316be411c8ec95ba81df2d9c3368b74816320bc0ca8819016201dc65c92e305b6200435f88e70c1613b46f1801f01de417c16040b19036065403a80b10c9a194429f8443204a032c4af83e885031cdc3c684f7103620bc0ca82db088601dc2a1853f1cc60a0481244f78f1a1cdc4008819105e1afc058819511ce01dc27b82df1cc53a363008731098244642b785e49d17388c5b94e81831e16626ecc843082600426e1cdc307ba346a1e5c54700ca0f2a2d8cdcf07c23fc21f8c5b115850ee61f783f107724cc26dfc6c9001a37646df4dc59b8a1c5a737cf59246539b6357947d0d55178e2f1882e99630f9c6584d9587be316c5f7878b1b2939a65168b8c826f33742fe873d026d399ea158b049cb32bec7f58663003e2c2a726cd5f1b1d0a663638298802b235c78a8f57002938e6775885482cf059c4f185e70bde024c9614e298c021cf476084c121ee158c4f1410f898e043a22bc00b0056115c41f4e21962e2c3455e8ad91b062c3a63ccc791649387ea4e8b749b4f0f9c673469f8e7e392a22bc8430616013c2e08e650fa61b1c3928da70d3e3d2422b4dff86f6485a6f3c3df1a361e543fa900b1f59378e814882e9bbf1b3411a4dcb86760cf40454dc98a4a2d626a0c70d1109146e18e888e8017050c3c18c6f0016065428d4885910a20ba10ec79904391a2e344868a92a327f47c985fd0d0a004c4f08d4112a13706363904310360e2c83f8dc7092a13149e941719e7205c26d3c6c710aa16a4ae4860121ee13043e789e29b4715bc0964da19d463c4a199c449089e0bf41994d9583260dec48b8fac9b1f1b243c18c6f032a01dc16f8d9f224d3616364876d28c2032c5214d5f8a72150c044468b8d1600426aec9ef16a534a61a0808a9a47006c36990229a1b1b6c6968d0d068a18fc67e4d0d8d92416c37986f5092608bc329807699fb1b2437986f528c2290c463ce930ad21da22d0c345172633f43dc85a1118e34b415a86c90de63044749871299fb2e4c3648cfd13ca32641a0808b091a34b43794cfd918e089429247b98d92279464c90430682) (ReplayFast.packedGroup 6 0x32b462e85db107d170e58c8c13161d15865938dfb157d155e2ab86971085155e421849b10aa201c40185db0d3200444208819103a3f4c144838a85632154158888a8aab1f2c3e6801089af132408885ee88cf50ac4f084668937167c42a88071006126c34c86970022335c20888411fa608245ac8acf1bde2c1224dc843082610440088dab1042119e2d384f688af10942d38c3c8887389459d442581ba107e7db840380163932140c6c90f061bcc2928f9127ce00ac88540dd956e1cfc66e8ce503060374365840300a20a0481a87830a4a1bcc22d8d84880716a400d80190c0212e42f385ed03763da2140cab716b21cfc66e8ce51f4e060c028903505e109865988acd172e2d5c5c08b4505020982143c6cd26d50a0668086a481bb1cfc6728fa70306100c14080dd156e33741438f9105e10a1e0c1840301ba2adc0538fd51f4e1cfc6728cdd1e7a180417886c90f061494379828728c2123c952816688071cfc672903506fe107a06ec73f19ca2adc7d38cdd01ba08246e44281956e3e9c39f8ce519ba0a043648b5900560bc60538d3b17062b3c5828dfb195225f435a8e51206d0a0655b873f0b22022c1128e51185d09865668dfb160506e612b8c668307060c55b873f19ba032a0c1c6c71f4e1cfc6728ab7014e06e438e901d188221547468051053225740c141b98e7e130455b8cdd1f222e0c55b873f19ba339426086c7098e30bc104823103723d7406e8f9104c236641408abb1c0e2af2140cebd1609098659988f5196a04ac47a89830982029c06e8261188a1a6442183eb0b2e349448c90ff159d098668888272a3103765938af916220edc98780dc8373130455b86c70e7e131c0c1cc2f04ee08120abc8270257440458840998db6181455f85f7164e180441f884302562bd46fd896511ee055c5989059222a026440d81b9071636649b6820910aa30bc26385f082af17dc0958843107e180405386fd02ae317486085551c99055e6d58b328257029c2fe86050d3e115a078c33d269a3712077d1ff1ede02c60de85c10259029e2e180b10e86060c929881702ae060c058874505021d0c02980f10256171405386570e56494c07785c308860984674879d107e2f9433686be84c3060c058874505021d0c02980f102ae04ac2e292530b86265c4cf8d251206119c0ab818301621d14140874300a603c409585c5014e1cac92986590c92126a0c1c15701de03c40c185c301621d0c3a2828116aa2cec5a88adf164e100c5a782611daa2d7c57c870905e1100e2538e2f2b022674588892522f635720abc0ef01e2060c2e180b10e861d140eb8de116762d4456f8b4f094e38bc4ce892513de100c5a940ef830602c43958b571bc2060c058872b16ae494c3a1828101e21d14029812b0b8a03bc26b8b9a825703c42cf812a81df060c058872b16ae03c42e187430e8a014c14085c501de029a078c0f125f603c401581830b863ab2078c1830b8602c43a1872b0e8a0a0421280f124a62cec5a88adf16ae2b0ca7094dd008a33344648261104a2f2a078c1830b8602c43a1872b050203c45818b57155e055c0778b9b1bc2135a078c1830b863ab405885c30e8a21c405887430b86205c058872b0e860a0455785c301e249c4276ca83162510960c180b10e861cac3a2828115ce2d0c5c58b5515962abc9388b648307170c0c18425080745ec20144258ac2109405881830b66170c3a282810ce2075c1c38fe50aae369441783b509d919c614080b10e86158421287450b662f2c2e1830c8ac302c40c18745050215822abc7930fea32e443e844e884b02c43a2818312d6170c485842500221f0442085b3238a134461485670aad10960588745030625ac2e18e628307170c0c18261084a170426b94fd1d511096212818304c216cc05887430e8a0a048bd8d570c3619d2212c18304c202c43a28281084a45ec6ab80a70cae210c61484171c6910960c1842509ad177e4178d1f1bc5135e2e180a70cae35ec27b4425830609842e191eb1d5d060e05887430b86060c6e98b3e8307060c0158d1109ae109423e80b10e561d142ef8af117363c3c56a45df830600ac2ef44d78306109401585c301621d0c3958ed529fa3f943388c1912b635cc4138a6a884b170c1408e8a8307170c05381831fca45ec5f84183850202c43a2872b0b861afc5df80b10e8a0a040c18b2f14922a2456d8af508fa092426b84e70849060e14080b10e8a1cac2e186bf014e388c61180b10e8a11f43958743050220b4578865d15ca45ec2fe94b3103a0edc0c193fc905b0924384949d23e6531a35fcb7315c62dd45be8b2b15fa092438491f28ac30dec1ef8de7105d04ae30780b105023b5440e80a70cae312c6b3812b0b96194444344cf8bce17b455581bb1d4e172a221cb2916ca2cf45708b671626527438492fb15f5055e0538de1099e029c2e186bf02ae100e51684f682af0a04058872b0e86170c20184cf014e1afc2b084430e8a055a2b0c5611fce2d34338cb6f180e2e6a2b0d2ed16bd055e0ab8adf182a2d5a0abc157195216d47f382bc82af24fc4b4956b296215840ab8c1520da0dbc1b88a1f168a2e6caa786710ba209141208103239d1afe2e180b10e861d141408da50efa1fd474883870d7d110e20180a701621d0c395874511f6240468e8925088636943b88e9d0ac1)) (q (ReplayFast.packedGroup 6 0x2c145998b6905462b3c17481370e662064972817116b2182c81b413789ee00ac5828c3d04aa2ccc1518acf026a07bc12d92e90d16195c0538aeb026e2e3410c925d1bde40343058b58854713dc61e813503de096c974868b014e2e7412a89e116d22ccc42788410f3a41fc5a382891cde2baa144c3890409096e27b8c3d026a07bc4f080a7173a095401583eb082e105441e80110d1615ac427901d16ee2c145998b69171a0a2483f8b47206e40cc5ac939b15d60c7410c9311076a20bc3b8825b13190a265b48acf1b4223920f7c8431a7e24240f3c417002105c679486b2826f278412a802b0e4a0a0c0b88dc0826b30f427b80a7005609545ce8b9516ee2ccc1448135122a07bc42781e7214a04dc5a386051e962da20f3cb330716206c39e8670826b30f45ca80a709ee0a245ac8255166600ac5828b9d171a08d457582a306060ae472f8135159e0fac20b841503ce004445d89790bfa3cdc5b442a3987a2e5427b828916b209545998b7700560adc5b4921b05e10a2627b802b160a30f412a8b3316ee029c5ce8649109e0a0c5c6823515d64e6c55b9337159e2da45a3869d0cb225fc2ce4235863a092411a413589ee029c61e8135108621042b7959700220c140328f2502de0eba12acda5081e151c5de4135987a13dc1a0825516ee2ccc27b8c3d05120d0412a8b9516b204d40f786d9171a16445b482a30f3a0adc181877110e62d1c186c74913e90ae67d48848856f13dc0158b05014e213c32c8ca309790a8e27b802b160a288c5548a69187a1f0c41f88410cae0fac20a868b0022213c2a490df192d04d627b802b160a029c5ce8c3d15d6092418e8135171a08d610c8c3904da1e744698841179a0fac60a413589ee0d0400b81350f32339c03281610762447c15c413589ee30f448a884f014e2e74575831d049200ac4178de3076a0f5c2a18a3b046a0fac37d88410e7a1e7409a8b46851316948a582839cb61e648bc42559b4a103c1e541ef922a032a09bc0a70dfa014c7ea84f7186e2e745ac8b4715d62e8418e8249103a20641c5874f122a117c2c18135002a04dc94241b5814e2e7209bc79d0ee2210441783eb01a70ed451d401593623d5c47e80d312c226042db86b501924862009c0130c0a380409b80150dfa004c302859f014e047608e8b9c826f004c3028e010b3e1f6c00a86fd002618142d3845f1092047448a84f6823b2064726874e802b004c3028e010b4e005408e80a7026e07bc0da423d904a2de20f7c13703de2bc44138ad9027a2baa0f7c1ef026e33742cf823d164e2c9482c8b330c960ed472e413799ba029c4a881370e9d08f60f78cdd0b4e08f448a87252ab508f618e823d1726086412a93111a22097e09e8ba084ab0edc59193151b9d08f61fc8827047a0ed43258dcf262a2c7211ec31d262208649ec813d171907be05385a715fa2c0c4a88c2282ab1a1441f411d8b4e117a04cc3f9262100560eb8013813208f4009859f04aa2d7c42a85a90b4e029c15b8b7d15aa37ec654897d169a2e942c180150d561ad432d865f0506047412f8b9a823b07345af8dfb12c2365c7ab8965169a2e942c18ab514ea28bc0f7911d0fca52141438af102662e4c15e8ef920ca385452984e5164612845ec811d02aa24e2143c313186a41a2141c01304aa2b542d3859f16be029c15b8b7d1bf632a44be8b4d174a160c35a81cd0d56197c32d8ab514ea28bc1418b9b29e61e8c47c8287084a2e4a143ca5318250a0e009825504bf2e8412a80150026167c2128ce3179509562d3859f04aa3dfa12dd19b0dc109562d38013014e0adc00a8099104a2b1c2d38b3f16f2160c54c8a591426167c2d48855100617346fd895b12c232a46298f5712fa1aac35a86690cce073412d8ae3070a04cc12a828316ea257c3cf8d4314a6415c3f5425b8b0637ec654897d0d6a073435586670cd225846cb8f57153229645098de920d22dcc236847904b624ec88d879f0fca2fdc6f7425b80c6216c3d3948484ab215462085dd22fd04ce39f8286802b029c04c80130b3e169c401825515ea2c1c55d8afd15fe2be457b8b0b0b0604cc35280dd12fe260400a8ad684ab029c04c80130b3e169c12a84430512096c12f8f7f026611f45bc8b2b2a0a2b1a144cb5f15aa24844ef41338cba04ca12dc01308ad095604c823d802635f2103cb5f1bde2b520efcdfb0b6a0fc45654099814e02642fe881d070a33742d58dd70e9e08f40ef868309ad077e0ef8855100e200c008825b040d08f611e912927ed077e04981df0d0e166204cccdd01321a0c34380110bfa215440388030b86095440e8289040f081c1518dce830f169c2d5885505624d14a6081871f0502662fe867519ba0c342fe85ab0b521d1404c85ef285e0442186ccdd0026167c2d387250e660c345e545c38bfa19d226bc09309ad098613085579b5e25e224dc26108cf06bc2cc42618b323a040f34099899a157c0498db4802716a424d84670aae02642fe80130d0a4b1473293dd2941026624d88550aae170c9de8dab0bb60bc405388550b56167c24d84670aae170c9de8dab173a213c20b81110d2e20fc2b685ef04c20e2c40d874f013219c65758acf1b062d1a2edc59f16b1170e2cf849b0b4e155c1f593dd0bbe1dc42ed8ead0b8627544148ac716e2429c57e45db814e126c2338557084a) (ReplayFast.packedGroup 6 0x4ac0ba80d703a2481c69a8df70cbe1eb4416847f2011090e5888b1b163204fc0ea8b17014e2c7c4ff8a85148a365448b8d7f161a2b6455e81d1063a20b44a08d3511ae3fb42db85b501aa033423b8a0d1412484c3ba824323c120b648d897f08664934357413f96322c6c58780a7163e20b455e8b1108fa304c2da877112ca32a44178b1d11ee25f41da813f162e570c3528b1300822c3209fc75f027d20b60538b1f161e2c4458c8b1b10922c5cae18b131622029c58c8b0f08fa082c3a78cff29662bca221c0a716362c7c7fe8fd5162a075c8468b131e962c3a105c1d5162e13ac58a8389163e3ea490d8443132a2c3c5898b1104162c62411cb0f13de2c4a1aecb1f0d4e2c6c061835d0c9b3f9c591435da14a2c647d4823515b107560ea82c1858213da0eaca2d161a0ae4591861f005a2c7c579835d164253240ea864d0c922c6c3ce8d8f16222c643628c39157a2b64351c6151c010d7615c8b23003e28b43518dcf0c9a0d7458c86c918de075416a82df0f961db46cf852286bb192458882b9164628b430f8b1f161a00b457989ff150a291440789bf138a272468e8d25183a219483a864b03aa0ed43ce87c50f9a1f2c66290d916360d7410980d10e0245c44a4819714a623e42558bd8857318ec7f341d58c3e2c342f487710f062f1c0ba883f10821a141f58b131632192c1da8b1f005a2bcc3c38ad903aa2c84a6482b9157a19243628b1083ab27fc5428a450d4e203c61389bf137a272410d8d1d179a21949128c1b06e210c408181d50d3e22e22f4c64b003e373c16a88bb0bd1107606c841c902f1e7c72747fb8c7e3f9a3facd732a9d1eb6333865b0f3718cc591479388fa1dd418d86e7135e38f23a2cfcf1639165619785950e8e20043a1c7951ba11c463c690670e1308bc6e746ed8d0e043471646e9854207d236cc0d106991afe34588428d3f1b8436f8213196519e618e8e1123ba33e447c8a53131919d636886d328d519c662884828cdf06ec99f406780ce16da315d40f2b59121603084848c4f007c31544ef8b9a13ba30cc01f130906de0db942c8b3316a42cc423d8f8a08f2099c01b026516962d4879a8b471f14616416f9f8e04d2072c5a302dd022e072808a82c30584045416582ca022a070c0e10115037e06f808a82d705ac04540b98172022a062c0c5011502fe05f808a82df169404540b7816e022a060c0c1011502ae055808a803300640b74017802e05ba088c0170221177656c8b0d163e343c80945db88f239ea2e2c52d1cf516863378d50867b168419e45c3803a2b422cccfe10bcd151666b883f10861f2c209818c89f737d459f44efa90e17546fa80fd1581135e4ea8b0c8927122c20b841512e5122e42188410f9a1a2a08dc11b06e5111e3cf8eb88297113c0a584488147454405144059e9a455a1a0c82727c10cf66868b0a8623326417ec33f1a51028e00887c701450a2e2fd831083d7064c72d863f01ca0b4c0f542558a8e1124223818f05ba01da0d6c5cd0d4e19640d69394847b1b3c525854483bb101417b883a836b17442da86af0d5631440e9854d116e05f649984b282970bf4993411d81d20de43fd9308821705f4357401d803a2d6c26b8b49021618545c2860516d608f47ea8b79172e19646038b8f1bca2d6c5c28b6b16f219646038b8f080604d2085c01d047a135c7008d81023900761a0801d0c1e206200ec60f1c0220945d28623003a183c26b8b49047a2e5c576874f0926123437686e902962e145ce81b5120224944f78b6b0b3e042c7c592a90c56080c30c8768836b2e5c1248b4906e603d45598b6b0cb23b8a0a5c01d0c46183c26b84ef173a25bc7498fe30d1600440ee8598803b00747e78b9c803b4e6c30784d7047a052c47d8d250039052e4e9828309f500760a58b0727362bb4307801d0b9603241a5834d2b42086458f8283171d007631f8a5b0b4606d400e85a30ca2396c3c593ef0556304429141ad803e2de20a5c60f09ae03a408a81ad0296172c40385a304aa00720a5c4d7022a06b407483810c1e0cf419d8ca70116150c0a583690c4e2e720a5c22d0516052c03b433d81d20e0494f91bf04aa08b4045848b032a01da0d6c60f002e006419e85a514b64a7411885430e21045607483810c1e014c0a58867104606b42e18ed5022a171419e8493237e38241b245c390460e043078867035a296c9ae81148217042c5598a5a89af135c2d5c3870c2e20722cec8631ad616f226bcb3509a608f45cb8117155a29b45138591160e135c5ad8fa9106a09248528b8f13320e5460145918c2e360226bd0a5068a08f47d48999097b2e74250d2df08bf194c5f7408180fe02043d644579f2204d21a0c63f16f108f611e801f05120d044b592b086830d041448b9d01df1b3c3e291ff29923dbc07787c3082a1bbc09685671885110e307881c86830d0411e43f182164ca208fc11f0e16042c2f643cb8d9e04d211ecba528b6110411e43a58036131c6e34341a8562e72192c1bd07490ade7ea82b7026a2f4c19280108627073c35942f195ea0fe458542e98c1e1b9215bc5a70c0a043449b42a3900a03c619d80f0835f113c22381af1a89096e59c8b8915e2406c5a6425586fe2ea209bc4c71f5d04d609a801f0cf24f0a09acb7709ee30f409a81ef04b64ba4345884f0cae278405382550056))) (q (q (ReplayFast.packedGroup 6 0x27a45b4470d8e0a0bd438046c58d2e2fb233ccf1316d1193609a8b9e8c673b34345883e8b1b163400846138d061a1c00845b999d22e522cdc7f913b61f622a0c0d700cd140e24a85ec87e312542f685e7021a0fc42bc449590062ebc42a427d84fa06cc00b427d817a06cc00c42698d561abc2978e1c83d31e843ee8d47226d059e0cc8158829f07944d4414b8012270442140fb893a27a200ac01501f61cc458780a7163e075458b85830e4a2c640a58b11029e2c8c00f8b1520661504589414f829e2c3400a80fb0e622c3c0a58b11014e2c7c3928b1903aa2c5c3c9873315b227fc5428a450c9a059c1fc891b13622f8c3d3867882cf005407d873102962c44587872503d1053e0a58b11002a03ec3988b0f0e4a2c6423e85b50c26005407d8725014e2c7c398814b1622258458e8ca912fa365c5878b1908fa1ccc56c85831d6e41a432b8abd0a8a2c8c33181d7162503ee0b38c6902962c440a78abd04fa2c4ca1380150dfa2a145228af301ae37ec4ad8965179a35cc45488f706e6460450e812301f63af40f8888104d2233a13ec015211e09f458c8167029e2af40a58b11161e31a45798de919c22b6213ec167029e029c58f801519ba2c5c13e8b0f0b0631a47d383a5002a1b1c0a58c2f0412053c55e8b0f15b201145888af3092a3af40fb88f30e3a0f2e6cb90f084fb3afc7148385009d059e586814f157a052c58881671626166c58b88190c222c747c8864b16321b143868af282cf206c0a780a7002a337428186010982059c027827d0796319a281c14f002a337458b881b0a061506a158b1c8a072c340538b1f157a2c3c352898710ca25fc69a814b1622344497e8b1d15b210941bf8b1921162bca0f4cd3518322c620a7c14f0c0a20620a7c457162e029c58f814b16222c4c40c8617161e07a42c18b19206611f458a85b5003e32a40a78b2288af185440c41e98296115a0a7c97d1449052e0538015029e1c940a585b9162d052e58f81e90a82013c56c8015029e1c943a28b0d157a052c3538503161e1a9409589808a83150400a414f802a053c2a0c7330e8a2c340f48abd156e2c4c2dc859b162d053e0f4814b0e8a2b649ec838b014e150458f8987103a1d1458681e9157a181c305814f162d150646e81e9157a1d145868015014e2c7c6b78707161d140e392860b0922140c28384bf0a81110e398871883d33ff400a82e90ff62c8c58e942b01dd052e00a814b05d23e7408a414b83aa052c1bd8b0d06fe46f42218abd162e074456c80150fb60c742cd8b1303d22c3c02286a512fe261c45188d710ca04946b18e988b3728c4482879a82972af400a8e2714c62c7c58787ad162e207410285f715b22c4ca13814b161a166c4828632829700545318b0f040a2b64022881d0bee2c4c58b8e27106a007c58a8f1312e222a40928123038203241ef814b06d120d65918fcf276d166e5918b170b06005437e89ff148a2c346888a3125fa166c4a7891a8f5b181c40e47078c1640322cdc4d3162e1e942cd8f07135a1e943338ed88c9b1e9433384d318563c1a2cdcb170cce160c00a82e9156e2af458981d11d8a25ea121c6691ec904fe3928f9080931b84024885f132504ce6e58808825701143638ced10c240b46b74015802a20d47ea8b150266075458b812b12fe35dc09f860104172c4c32c93e0827f04fc8448014825720d47ea8b150256075458b8b0d027e005439e8243103104ae09f801522be108c0998abd08861f6c09f80150e7a20d458d8a85148a082c1bd838502562b64027895b0492314c5e683730f5a305407c860102ce244c24e8706841704fc00a873d103504ce00a84430fb604fc10581332aa22bca099c015027e1cf441a8fd5068a2c743c18cfc802b110c0998b0d0b36075458b8b0f106a2c447ea8b15163604fc3ed85831e962c4c326812b0b6a082c302846d15b2014c58e8249063a1e0c36480152a3a1faa326c8351faa2c3c0ea8b171fce2c8c3ed8133161a25846548f5712fa1a9475b8abd0cae082c41f879d1e0d166e0ea8b17161e20d47ea8b151636029c58f859b1e963b54589459b814e2c7c09981d5027e2c6c02890351c4104ce0998443814e2c7a099c13f0b362c5c22181328b3704cc1c38c4c82672c6c587859b1626129c2118835162204fc55e80511c3219344b4873f02660e1481a8d2500de2bcc1048ebc8c9b2c3c55e8ad9008a2c4c2538a85148a09249638e191a12227c4b690dd122643aa2cdc8351faa3f9c3268b228a8312442a0859b1a9a1bec03a8dde906b04fc7db8b1c8bbf1b2c04545d79d6627ba09fc0a7027d053e3528b0e827f053c09f8ab7027e177c0a79337161e082c55e8b1b1626509c25385d712da25c460e890328721e748bb88408f5b0924a138372829f053c309c1d5162d053e0538ad90bbe007c58a813f16362c7c0a78b0f0e9e2064827860f1626184c55e414f8f5a04fc3058835157a360458e8af327b2053c46a845f1a4a395241ac7ad027e182c40e8b1d022e0e2c416d30708bd1eb63a2813e8c9b010458e45df86ba2c5431f813e86bb2094591413f9faa04fc32642438c2e180455e8b1303a2363209fcb1d163204fc1218af306ba01042a28b130cae177c2d58abc8bbf303c588435d95e62c447ea8b1503aa2c5c0538b1f13fe2a145228b0d0bbe0d743b88bc7157a) (ReplayFast.packedGroup 6 0x32409180f5256617aa009c013014e2e92029c0531735004e5d08013083e2e4a0bbcb0b17261c9419e4053a4e22dba009c7db17421afc5a68af100a61a9c5178a75027a28b43258b41002a2ce41da8b0b063a08647f488f311da349460b8ced179a321c48c83531ade09b456a8615002634445b78e310482091421680f5020607040a28bd910ae064445b88e307d2493c15f8177053e0aba385c2d50ed51afe5d089fd09d61a3e09e86899ff60052341c7690eda15a42914647974205747fd84a103a907fe38e81ff1b890c1e1d58d2f03460c1c38c41af86f60f7c0d7461188da10fa300c095012204b433e45e9907e0c9442045df93061a922e4cb6f1fca05c22e1c56b107d162e5998b4717061a9456745758b862de45c28b6b1d0a3c4a277d2131665126e72d806505ba06ba245c3b7262111062b3876e874b1c941d2443f8e4a405a1f2c9df169903c63678f6d1b9603c429084c714ce14f2162c7e50fda0b141778bda87af196433189ce861b396c1f286531cb6339c119830d06ce20146e5848d0df10c3672d82330ca6339c2e486f90a56177a178c65b0aea1aaa034c0750f2e01a2130d0a30c0604342d785e683972b5c1308b0903962c0c1788ad704c22c240e58b0315760c3450a438b907e210420a86c4861b1e7456b8b0916062bd440989bd179a5274579830d062f04f4582430d96122bd457f8e710cae20fa178c2f121d1072e18681cb04c22c2455d8af5062e2bec7198af318460e2c0f78afe83cf1a2c0f3438b95f603f4695812e862f072c7338c22861b09846428b08839709845848afd0396321455d801f1616496457a41cb95f609845848ad715ea2bf400f8b0b07ae1e741788abb061a2c143678f6d03962bdc85c85fb160e4cb457f41cb8f3a2a044fd8a41008a20544e289bd139233b46cb8bcd10ca47cc17b9055062e08fc390849d098e138c27082fd0aa214b45798bb50d1e072a186cafd04c22c2456b801f16160f5c57e8afb102a26f45828bcd0b4e1e7457a801f16161b3c8f9823f0e42131ca01952884c30e2c56b8261087e2aec57a921715ee01140ae8e2715fe2c1c0e8859712fe261c45188d710ca049474c836b25f909861c58abb15ea11047ea8afd061a098457b8ebf15f6250c245426189362bfc130843f887e2c2a24dcabb15ea2b5c581830d0716360c583873710350c3656b8b0307162aec57a830d15ee49c457d849b0bfa2bfc6c180a7160d126e3e9881e861b0e2c1868afb0c022072186c4411faa2bf455d849b061a308a24dcaf50917241457f444187161104305881c88832b5c1c58b0315762bdc9388cdb15f50f5e41882f121d22c0c55d8825104e2c1457e8af30d9e203c4de8c9f179a0dc441d8c1b01ea195c57d85a70be22fac2638e7f055a0f5c17e8d2e887f20944138afd08820052099c0130266191c21f4133a09e04cc2cf85fd22c504ce0098f770bfa413c099859f002602d47c6870b098e4a9c05c88088267167c00985fd209e20741bf86470e9e10fc38584c7026510fe2cf85fd1f3217b434383039d4e4fe424b85ca8027004c2fe8d80823f200c08f40138bfa1a9c009843f19ba212408f864909160c0c249c82700290c0e2fe83030882444409e9403098e179c7fa8492891717f490d86a70026075c0ae8b3917262d345858af104322d7c2459091132623dc3c88fe9076a2c8c325863b06064444a0184c70a8e179c249c46b0d06149a245c15d16721dc4181943f0029119e3679402887f24540ae80150c763fea0aec135061a0984277881d070e206439e815d0926122c3c186c90b824ee4233426184c2126c4ba84ef061a207463b815d107e210c62e843f12f1126e277830d04c225d440c873f0e7a31dc34286891c8e2e545a38aeb159e49c47cd4261861a13bc40c873d02ba0984249848b0f061b249ee93b90d16126a130c30d09de206439e8c7702ba162c34285e90fb2565c13045e989de4b122c5c4ef061a206439f873d18ee4afa2abc7a311110c3618685e909de155c3dd87d10f9e1afc233c68b0022024c23345578bd213bc40c858b10860c2c2ab87c10fe6472c008455789de207440c830d0bd221243a783850936024c2ab458b8b1617a22dcc01905f90c362f4830d0b171a2c3e68134861b17a4277830d0a8a2074500900d1086506c2c58c5c861b17a4421830b0c2213bc00f8a01201a0c342dc8835002a266441489d516ea2b8c11a8afc906b124c09a47d9908a4f7424d47d3814e1d3a2f4c1350c9601942f447ad908220fc20a868a8c23007c5b981351052124c0ea45b9805613bc69385c10ebe029c8f5868b107e126c6e789fd0f161f4a277c4ef299204d2277c5b9002a17f42778a828a2b151409a44ef8b72005400f8bb109de1f641f586070c2218543d6851508051eb63d68e85159d13be2dc80150c22185400f84ef16862e2c56584a71c3225c427b89031c6625d459744ef8b72005400f8bb1003e185430886070b72005441a84ef0cae20a441f8b3f16a21e74763483592e2240c2dc80150c2a007c27b882912ea2b1c7198b2a8b73124c0f785fd0c2218542dc899d124a2da43d68b948b7317f42498b6903de1f6420a868b107e124c3ce85b90c22124c5a347d9891604d23d6cb471e5a2b3a3cdcac701ae2d4235fd2e90d7d07be0f78db90d15079e0f388428e8b)) (q (ReplayFast.packedGroup 6 0x2e9c40689bf1a3a1b8436f89c7130626f45e689c51eae0fcc2118b89156a28bc53a811100c211d4296906528a61ad42c8925f033e0bbc45e8881010623ac18f820d04ce214407b837282232e9c5d2880d137e347436f86e1041227147ab8ca907e6108c5c48ab5145e29d4088821904362bc416288750b0621b402581c7230e2d7a0e3c583169a28bc55a8875125e11b440689bd1ae6271460e85b30902114c10b80c9038e2b5414783291cb50a3e1c1804d153e0a3c39a823f0e0a2e6a0e3c80d138e344c4de8d73038e271210bc63f16fa27a45b78be70bea172a0e3c583169a28bc53a8123024e03d40e386a91fba31441758b6f18fe2e6a088cba5174e20344df8d1d0dc2082436f89bd1ae6271460e83f317122c2c1ef85cf042e114423884531b964c7c5a6939d06c2022c56a83771f7a044470c8b6e82233bf463f81bb0221085e2d9880d137a2f344e28f57156a28bc53a85df06ee0de45788ad5042e283443a80f7125e0dcc240826726b5177e10483df0b66108c55a8a2f14ea0da406480e90bbe2b5443a892f0902160c1628a0d01ee34522efc2bf1cb5173e1f98ba7101a26fc68e86df16be11dc58586e107be2d7c73b8209156a29d4064836906ee0de4578934315a9167647781be8b23203464987ec8a233c5c37944978ee2272a245c4b3207e120220fc65f24750fce1f98b231ff61a541f98b2316164f7c20f912f16bd107e5918b39076e2e9c2d98811137e3494703834b0412034420f8b93174210966378853001a367c3a08dcc883f2ce45918ba7102226fc69283bf1c0e2ad453a8a210dcd0fce5d383f317262e8455a8a7509422d7c73d880d137e32a42db802d16160e3485d83b51d06309a1f9cba1174e31bc00583b525c62c2c2a1951f00190ea610c8d7506a721e443a891110da0ea41e240e181c2172a19ec01b0dae1a0a135ccb10bc505de39e87830d9205da0c8cad1166a38cc5b541778dea1bcc521848f09121a0a033c8c70ed9014e36485250f0651843798e93091e122404a826b0d05004e02980130e7a1ab2009c0a702ee2ce402980130c162e4c0c88b9b15e2019c5858ba517420c741a98993133e3a743b883f3002a3ae419e879d10064a3c07243f380ce418a1a9caf11726019c5858191173605dc59c8ba504322374900401383223f540098b8916be2e6c03380a7174a3fec9ef835316722bc418e8b931616086455a8a2f14ea531c1248c3908fe09b42ce88d511b634744c181e91d390d4e5d0819100ce2c2c5d68ef907d6330a0c8c0a70321081e17e88088323014c578801300ce05dc5d28b3916162e24847870720fe2b540c88571002a0edc288891b207906467f2943082ef014c2d58af100ce2c2c5c9821917423f3c103416d89760bf2033c05300ce423c6ff80670026014c7ce816d17120fcc5b7406780a6004c5c48af100ce2ce40bb83391526344447e891b0b22064456a417780ce2ce40098b8915e205dc56a802b1526344447e891b0323029c97e8ba482ef05dc015868882ef0e047ea863d01d235c48df416d96de3f940158d0a80cf014c6ca8ba080a7004c5788b4d02ee064456a8067161605b4029837b1c4e096c0ebcfcf174105b659c80671616064456a801317122d340bb8b6f15e2029c5d2816d1726199493d416d814e2e840098ba500ce2c2c0158b3903222b540bb8b4d17121b243c1813f114e1c3c2ef872512022a4a09fc0a717422e945a6813f03ad019e5788b4d03222b54022801317120d140b68b5f1796035c6778b3903a2019a0b6cba115e2064456a8b4d008a004c5c48353014e3f3c3c18ba5167205b40e889471152237443281271ade0d1c81e416d83222b540098b89169a05dc5b78af102da2e942c18991084a41a20b6caf1169a064456a804502ee2dbc20f88d902d910963088b9a86a72d34578819115aa004c5c9821906a5107e24e84a71ebe2e6a1a9cb89014e3f3c5d28b391ade0a062ef88da8323029c0098191022a2c2c578860f02ee2e245a68b6f174a2e842c1828116720c741a98b9b0492129c20f8b930d921e0c21286f91e3a11b47f28c7c884b2bc459c831d0412290c136876911ae1e744d88780883f092419e91251dc50d4e1408b3917422e940098191022a2bc40bb8b6f169a2e243679063002a18fc5be8e5b1cde1e7473f428197423f3c0c8cb5f02ee004c5c48b4d16de0a0459c80a7174a2e842c181d703222e4c15e903316fa15c400a83038b6a256c4b08ca9179a365c4be8e311c2a173c75b428182ee004c053825b96be2dbc5a68b89174a160c677816f172640cc5be423b97363f5431741d784762e6a0c8c725050105de0c8825b16be3b5458580a703ae2e840bb84a106050cf61248219209641ca181cb39002a0edca57417795e2075c59c80a7174a0c745d08ed5161605dc10c84a1002a3444245425b8b662e8420185b3057a16d40538ba500262e240c881d716722d345c987930b660af45788ab5145e29d44b08ca91eae25f43c0825b0ee607a45cd8f23022506465a6801317122bc456a819116be029c5d28ba10806160c5c982bd183232ac83442af971234845d24191832210945d041918ca2064414fc59f0bee4c342f681bb060506465788ad50b3e17dc5a6804500262e2424e80a7174a160c271893d128e365c62988a913023ef426384970b96) (q (ReplayFast.packedGroup 6 0x2a82029c5252a1a08743c186f328c2014c72d93e6826304541388ab1058a2a240b78aad026208e485783b505d108e608a86cf013e026c48d891d11ae3d5c11c42e980562a1404f809d014220bc3b887ed137221941f68432826304541388ab1058a2a240b78aad0db61b3c132809f01422a0464d88d511ae34944d88fe90fda455c54287710f3a39fc38b876717d604c2162c81b1f9e31a41c38a9115022a8c53c42af901e271c4c1954084e305bc55681150d9e027c04d880f138a3d5c6768239a2ae331c138416f822a09940b741cd813e027440789c910ca0fe4219416f8d9e1ecc3be87690ece1fe43fb823905f214d4198813f99723e1208ac16f15621cc4546805700b201e403d807d00aa04fc4e18265022a2a0464d88d511b6349463a90cd08fa2a447e78a891fd21284542411582de2ac43988a8d00ae016403c807b00fa015409f89c3013e026c08a823f04e2236c63a81cc822b05bc5588731151a1cac55686cf0136028408a88db11ae31d44d884e3093a1c843ce9156822b05bc55887310e562ab402b805900f201ec03e8055027e270c132809f013609c485082af058a082408a8366858b1cc454682c5127e20b44da8a90858b0ce45428a8d01360284271849d18b20ade4138012855f1cc454686cf013602841da82af100e0ce46e58a85056e4334271846d08fa1274548872108d61d6498442b7876a251c43282b7013e02741f6842c855f1cc4104872b155a027c04d809d022a0d941bd8381151229e4157894711522194092836b08590abe54681cda19a11f44168a90822b2a34367809f0136027405080c9039a4334271847d0dba12745488721022a1e7453c87e91922049a0e6c0c90136027449f8947195222a40938a7901d23c6c548416f901e2714676813f1016099404f809b193609c4850823f041205bc40989c51b2e0b143aa81cd06ce0ed415741cd8672372c54284bb18b20732162c6cf013602843d9872d21e61c82157c2af056f0f7c54442af901e3414857425f890e172a11dc6cf098e1c842f3866f0bd905be06490a1013604fc1328c9b00ae016403c807b00fa01544e1809d102626fc4e38d1d1952344c0938a7901d22a4435b809f014237e4546872d0b222ab209fc7250e4e2a343918aad15621b3c04f809b0142204c4e28f5719da365c85084e5041211b46aa86f881e731cc27140dd8d9e2f82061c91f0d5d004e00980f30186004c39f86ac818703745af80c300260af409f837f07120e145858ad5167246bc1db825f164504fe009820501ba3f540618ba1027a2f9206ec0c30c8e18e4061c013171203740538ba502de030c174917f15aa2adc1c28b3903a203cc5a685830475030e1578b9b02de029c5d0801304ca03cc7e78b4d01862dbc2538ba51712160c59c8a75156a2df47f2813f13de3c840e481d112da1e8c3d08e0e855f05bc55b801282df03740098e0115aa05bc06e881882df029c06e80130e7e1d245a689d912fe0f941c2881c81bb029c06e860b169a2e245d285830c1e2b540b78b3903a217dc11dc63f0b9105be0eb80dc827f2e245be8fe513de3acc15740dd802603cc06e801302de032c5f240dd81ba181411d897f16de2ce45a68b5f1712029c5d285831dca2df42b88b23027e2e4c15e830284772dbc5a68b5f171234d46bb89d904762e843c186110b6903765a680130c360adc4bf80dd13b10ade56a80a707c90a3e34291c31b56391c008425b94e228ac5db422f908220fc208868a84531cec8f74217a3fe1514340832480cf0a6c03341cd904e2ad20e1c9c51b2e43320cfc01f14b1044e241903f0965044640689bf1952302473d910923c1030e31f816f0186007c0098fd50e6620642b88b23014e344431d8b3915aa2d7c5d280131712429c08982fe8187007c0098fd50e6620642b88b230186029c09a86cf16be2e945c982b70c2a185c5c482bd169a16d44ad8961179a365c70a849d0e3a08fc12d84e68187007c0888b9b039a18fc5f58645018614ac0e1819f1faa08cc11788050d962e9c57890e927be0fac0b591a2839b007c16481cd0025044600f811107e6007c936801282234bc400f8a4f27be2fac32280c319ce0f842958110839b1cfc16441c38186339c37d40c388da007c31d863f16be070c36380c30ec1071e8038367019232fa0e1c9b7033f2fac3cc8229003e3c74906821d05be4f7c088c619174103de2bd865b0d55017e403926110a9012e5d38ba5101a271c4c189bf1952347436d83f317121b8436f820908da03dc0cf85730b0615ec5a6804b16160f7c0888ad5039a1abc32b81c300be18fc7f2405f8bea017a0e1cba7101a0fcc4df8ca907be044456a8deb16bd017e7b0836106ee013c27f850709821d32025c209174e20344df8ca9156a29d410c918715e20d145a6817508da20344e389831a26271460e8b89156a29d45af81c70c46017c2cf85f50b96396c32880c90652070c56a916f039a285c63f865f024e2e6c02582eb1db5070e147804d093a38ea02fc62300be20344e38983137a35cc4e28b89156a29d45b78fe513d23144357848b0902070c175892a838f18fc5be419f974e2e9440689c51eae1f942c882ef00ba26fc68e86e10412271c4c18ca908462ad453a86b50d5607340e1925f15aa020c475831f24422c2c1ef811186f236a41b440f7974a) (ReplayFast.packedGroup 6 0x28672c8afe813f0ad4156816502be145c03b409d8efa20bc05387db079e2c846dd882900f9026e3a391ee80fb2de40538b7a80f710e42af87fe80f32774859876880b31ccc02bc7c50d9e1c5c2e185e880ab1b149b04021801200840198e1a80130274004863f1531002604e809f152a01e403d805700fa015402c809b14f60024558811514fa209455a815d153a4cdc54685d7063d02760048ab1014e2ab404f8a9500f201ec02b807d00aa016404d8a7b022a3f5454c809d0e363d2c10e8a9c813b0024558809b1faa2a6404f8a95013a028409380f31539049e0048ab102ba05ba04fc0091562045453e809f06fe0e245408a79156e09c204fc09f15120024558807900f6015c03e805500b2045453e8f3d132a336c54689c31522049c4c58a9c824f11f402b8059022a02844378c18813f01e403d805700fa015402c80091562045453e8385132a270c79e8a8d19b62a4423e8dfd2199026e08a8a7d00122ac41028127022a29f40048ab1013e026c04e837f07120e145408a7915120fe4219891b114623f492c8a95156e21ac5484127822a29f40048ab10e6602740508ab502ba2a741448e4b14f22a04138904f152a03ce17781708013015c02c807900f601f402a8bc9101e26f45e68009047e03cc542875708e103ce0798a89029e308455640f380ae016403c807b00fa0154004823f01e629ec679879d13ae053c556880f139221944de8bcd131e42bc1b28a85076a0fac3be8c8881e7053c556880f139221944de8bcd0f6603cc5448131024e2ad2079c009047e03cc542875706de0aec55a40f3822a29f4397832f0efe417c3d986cf0012095c12c8715079a01dc0798a9d05fe2a5409b933505fa058420681d91fae1672079c1e30ffe2fe4079414f901e272443289c7130626f45e684050f3a2aa40938ab502622a2455a814f107228b4a39414f9b160022093c009047e3a6a070ccb9105d002607080091f9e2aa2004c00903862a3408a8a7d013602840e640e181c22a541578a9d1512053c53c8127102a026c04e89c71392344c4328125026203d46688ab4824f070c5468a89029e29e4004811514fa026c04e80a11522203c17489c5138e2a846cb8d130076049c24e80d709be4da4540414f801203841578a9d03862a3408a8a7d013602840a781cd95220ba44088aa1138a0f2c01d414f952a17fc5f3814f07f20fb455a8a850d0a19f49b0414f8bfe027c04e8433123623f477a8cd10bd608e455a40f38b1e0042004c07900f6015c03e805500b229ec1578a9d01e62ab40e68297156a079c542800907d60fb40a78a8880130abc54e80f3155a0a5c55a8815139221944d18a89029e4714004429781e62ab41578a9d104e45ec0ea428f9efa20ea11cc67b0471053e0e18815138a365c54680a10136138c24e89c71a26038454a82af153a045453e809d029e0cbc53c8051024e0a4c14b820906ee2a0466280d7076a2a4422585f30d76359a0e6c07900f6015c03e805500b229ec0798aad102a27146cb89c71a26038454a82af153a202c08a8a7d05922a6439d89c3039a1a140b7c825156903ce40a89c910ca27147ab80e1152a0abc54e809f013a455c198879d156a2aa4342828f108e2eac54440e183862a3403e807b00f2016402a80570b9a038453d8c732a7d03860e18a8d0136028407980e11006045453e849d0e421c743ce872f080a2ab2070c1c3151a17341578a9d022a29f404d807d00f601e402c80550142015c16289c302de20444e289c71b2e344c866956b09c60c0c236849d14f21824070872f155a10143ce87210d9e2aa2070cd230e3a1b4407042c583862a3404d80a1102227146cb84e3022a29f424e84a700762a920e6ca9503862a3404d809d01420ba42718a91093a359c5f385f9058a17c20e1c1cd155a070c3ce84048387045453e81c3154a1cd403e807b00f2016402a805705f21c620e6c05700fa016403d805500f2045453e81c3154a1cd45e88bc8838720440e18a89085a073455a809f013a271c4e4898310ca10cc1f584d928e510b6544842d039a2ad2216c48b00fa01ec03c805900aa015c21641e78c663b343e081e689172a24556848b013e02841b2880f07da0fe44e28a85156a3d5c3f5879d0f59122e5568a89013e02841b2880f07d60fe44e289c7156a3d5c4c187eb0f3a211c32b94728387027c050848b150a070c556880f138a3d5c3f5879d0f3e4a0c55a41c3822a29f404e80a10b2a070c54e43e5865e0f92245c48b19720f8c08a8a7d09ca2ab43a3832f1a364202272c80f138a3d5c8ab879f10523672245c11514fa027c0508827156a20bc3b88811138a3d5c24587ed1559122e3a3832f10fa36c4004844a88e336744148a84885b187c5e443e587062a5a198c09f01420cc21b2c8111a0a268a198c79f192a203a192c16100ed0c7e54e865928e50c0e04d809d1f290bfe17790f485f31b3c5e442ef8cb2198c6ce42e98136028423e8c8b1025070e780880c82df2a44546880d08fa070a08ac115156220344e28ced02dd0b1607a94aa822b045455a815d153a55044bf88d702dd09c604d809d0a822a4208ac11509d608e64128a98843b057455a8825153218e47ea416f80f201ec02b807d00aa016408a953114f5045603e807b00f2016402a8057022a2f22098c3f91345045608a813110a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dd411a8ae327364cdc56384b5167d01665bd8135005a2bf41db840316e601f45b8878715c601645ba861916a2429c563921b1f522d842f48b3f0f861e74439461996f604d402c8b7516e201f455b933716c217a459f87c30f3a384a30ac82f032a347c1f48de305aa0d0c34144039f6e100a308c53d05f916e619c86b88b1316245cf41b7803e50741d581b70b7116264178bef0b12103c792875b1081162600f8b7b10522c821f3c19307ce0d8a01cc6c70b121e3451987230c9200e2307c56b1f950a7e2a18887053d182e3ce879f1082004a304c70b256906be7fe81ae8b7f16fc07245fd8d2e46220d7c1af05ba396a2f9c2e51cb506b60d68b6a80ab17e402a45e9825a0044a1188428bcb1b44a24455796fe2cbc2ab89050026007c5b945df810623ac19045d985ee12522ebc6c928c21be22e9c72900d1173e39c90ce8b9320bc3288cb88b8706ec6ee45ad83920f322cecba719e62e6a2c7cb8716da4e3c32c801f16f5157e75582ef0e01155e5978a3116fd15064e68b628a6b1a94562452d87864f8a201d02b0e7e100a295c6511cb632e43cc882e8a0f2094009427d84fa078a27fc47d189e1b7c166847084b709ac0f141a3a1ce1b8a088d1c103450026004825a806700cc004811089fb00247f943a980120ea21a9c00906a507a6004803303d109a6019800904d113c601980090aad0a1e0048033050d13ae00480330d3d12160048484877300cc1dc44e98012294a272c0330012315a270c0331cd9136600486f0842b00240198214895300cc00484f0807f002401f4495801200cc3d84493806600248f0448b8066002425440a580120292238c0092675118e00490c488af0024842414d806600240a6444f8066002433b438d801200cc1c641018066002408044218066108221fc009270910e6004953a885b00cc00489d0880b00cc8004401801218aa1f8c00917b50f6e004905287af00249aa43cd8066002480443cb801200cc85d43c78066002489b43a5801200cc8b8435f801200cc1af4389801200cc2004365801200cc871433d80120f1a198c03300122882196c0090066461a18fc00900662862181c03312ad0bfe004803323310be6004894485df002454342e98012463a164c0330012426a162c03311790aee019800921550abe0198fdc853300cc0048ff6852f00cc42642818066214213ec03317b109c60198009176909be0198009110109ae004803311f1097e019800910b508e6019800910ed020e0198009010508760048858840b002443c40638012018a0fbc00910e9079e0048bdc83c7002470141e18066002448941d980122eea0e6cb2d07ae2ca20e1c4930025039e1e480e6833f1c4c29c833c82df0f548d485e28097012c5c94091812252ec14a40918ede159c350853b01224a020a7ce391e8904c600f83df04d5028e39a86cf0145023e21b808e81e33b0c078412b84fa17b2093c379010b0f7c199812b010900f601e837902de007c09383df0262053a0c1c24504a22ba20b7c183033e183431e83db02dd067e0c18fc70306067c1bc8b59104e2c7419c8e971b59067e01e8811137e32a45d083df06f236a46d6836906720cec6e5950d0b5a13a20c1c12706f220444df8ca917e20ce46d680c91b5239dc7bf417190522c8a093c3790c1a03a40938dac82df049c9ce413187be00f41bc81e50261053e2f1882f03c2370c0954131a9fa04c2091cdcb100e18340914131905e04ae22782dd0665049e6e58807024703a412f40f1ab0a004201cc8e7065a396a019c033029e29c201bc4c10e6a12545e140358e6a130430183f0806703c452a8037006a00cc52e83731202249401a80390bb204bc331812a806705bc532803313fa2932019c12314ea00cc31f882514b1048e0c184d301e2295401a8039003e057452c8a5d024e174c0b8896c806703c452a80330072294409881230307029c536412382de29940918a390e4a060c22b8a5c830705bc53280f114aa00cc01c85830306137c236843f0f0629a20c1c035127a365c6b989811e223b94095c19f14e9048e0788a5514a200cc01c812b1492048c098c18314c1048e52880f114aa05bc5328725024631a4520412b89a6045c02880f114aa29440b78a650846070c530872502462904231829914da28f4095896d2299048e019803501ae048c098889e838703c452a8a51006600e40c1c47d09c224f4098cd73229903c60b78a65006e00cc01a8039030629848478a4d038628e40788a49026228f40e68a5108fa13844a388a911ba412474c8a5d14da17f469841cd81e229240e18a39026228f40b78a65211e29340c18037006617dc6988a6d02663a641408a5c8263070c51c816f14ca00dc0198035005e1ccc520904f24462942078c16f14ca338c0e18a3902de29948478a4d0306298451e81310bfa17dc52e8a511bd229041bd8e2714da29a4a1580f1191e2962098cd271482060c8ad813111a5070e0b78a650306298401b8033006a181476a8a410dca28f410c8ccc830705bc53287250d8e00dc01980a7030633745368a3d074a2974847904f185e082487c8c7b04dd05c66cb90f882df503c4cf89031375057e6388e98829f203c4de8131979a26ea093c66d0cb2004c0ae8a5c822b1c9c36384c11a7a1c7427e8dbd03ee158c42a85e481e7105c1d6815f17dd) (ReplayFast.packedGroup 6 0xce441785e3263205bca14837d121d0d6e4e48865137a2f341fb839708610d4e3ef84f1053f10bc0ce843484d3079caca415d937e34941a589c910ca26f45e6907906e2354c0fb80ad221d034e08b84cb17162cc45cb815d1702007c5ba8a1f16ae145414f835b09a63ea45748d7f063a2c0c10c8353123625fc4d88e1101ee14d472b87710eea09a4417818307ea034a29ac831092a0bdc68b909e8a2b2d5c08b84cb16622e5c76a921b0c0a2c0c57488190e9e134c1a9891b136214543ce8edd07164d4228acb31063a057400f8b951cae1dc44178de3076a347c217838b181613fe3e686c486a72c0c5748b8b04322cc450f894111ae23c483094a70692218c83a83528997007c0ae8403026913164148b1a89871c2429244bf870633ea25acf2b08bf0b2c6134029a65e00a2221cac515c207b610c8ebc82f302bc0bc815882ef007c0bb418b831607b21c4c16507590e1e2c2806312b10c0600f86cf0f8a1c6438b84bf097614ec14ac301052902d64ce899f124a23744328a351c2202d21c2c01b098a4dc219dc33b24c10e063c795de86ff0fd4135437b8d5210d2154c535167906b60d68b8484fb034406c827c853f2e045b386630cb2004c00f802e80f70cbc397807b0e2d01ae209806a838b47943ee8df88387194c68d41738ca2396c31f92e302e60aa20d7d12d113609ba0a4c219196d05067ef8141025a06c40a44085805e20345bd407d96e2192c5bb4059805a2dda020c4f1207500be5bb80a716f200bc571804116560c7402c8b7300fa20b4250845f15fa00541da8a5680fb029c5bc802f15c60104595831d00fa05745b88059010a20bc2f1878b032606bc57e802b1f5a00541c083ed158e45049e7891b16c223f4a158e1e835f01f4042815d0bc605d4417877116a2029c5bc802f15c60104595831d00b22dcc5098219035e0edc1e081c31282235c478906121223af41a941c380fa02140ae85e300822cac02c8b73014e2de45b8802f15c60c744178771043206bc1db8015078205d4509891b1362384472b898d055e1e743d1838b01de2dd2042c0a716f200bc571804116560c7403e805916e60ed404287710f12401c57e8219035f465c48d89b11dcd02161da80a716f200bc571804116560c7403e815d1bc614e42d18b75010a2bf40158a3f0029021602c8b7300fa05746f185390b462dd41da80a716f20104595802f15c6086418e888f26220fac305404180fa00bc571805916e6021457e8b771f9e01042a28b5116c2195c8ed8b3f181e16ac563408582ba316c0d78084826728b45bb407d80fa2dc40098135027a3f9a03ec01300fa2d447f384a1026902663d2827080fb004c405807d00b200bc5b986a715c6284c7f38ffb00560e1c57e8b2b043237bc8ed831d043202641e183c112c611fc1a988d511a632a45e68c0925ba124a042c0a706f60f7c042818f0bc502d6436826e805f01640178b51266e4e6c59f8ac7014e2de41bf873316ea02d45b8815d0c0e04cc009881d16c21e7c1c28ce9099656a205ac02f16a202d454d8b2a816b00bc5a8939b158e4cdc59f837f0e662dd40538b790386016405a8b611c82071400940b58e664e6c99b85f7053e02d20e2cb790d4a261c432897f1d4233a43ce81351082117c1f581c486ff00bc5a89337167e029c5bc939b158e413c40c881b16c2181c1c28b71165628c4352801312fe23f434e8c1b16ea0ade1f58289a3fe2dda0e1c02f16a220b45bb402f805e2b1c7d48b3f101601f40e18b7100b22dcc144921b16ea570c5b041c3805e1a8c563402f83862bf41bf802f16e227cc40e402f83862bf401781c315fa00ac00a82b703862bf41bf844316c23cf459f83890cae202c03e8265107e1e7428a858300b22dcc23e8b7514262cac0e886a51a0648b44bf80d50ee625047508eab09fd110e5ba880b00fa070c57e805908862dca1c4cb7503862bf4405807d00b22dcc1c48b610887570c48b8b3e87132dd41c4897f101601f40e18afd06fe3cf48914389901601f402c8b7303862bf4015801506fe284c4a08d351e2a3c9c5b08f3d167e11f46278f1b1c2a1b7c10480c901aa12943b887730eea0da40f38c5b076a0e2425a8b2a8387035c02c8b731016130c59f8f1b12ca32a447b897d03862cac03e86a516ee2dc4889864a8387130c5bb8385022e16cc405881d145a186c22180410385130e3a48ce1165637ec4ad8965179a22a447b8e5116c2035c5028c1b084e37b210bc4610985016610b880b00b1085e7d38ae30b8205742a58b3f042e2dd42f48b770d921e0c0208b61094e092430a931d0ece159c09646158cae1e7438f45e98b8215145bb42178b821b1c392821716ed152e39e854a8b83202c2e080128987130ca5b45c19bae361c221cb7b070f2ddc6d28547177a102c206801107d61dc40158afd079e029c2018fcf17de1e2c5b980cb0312063c57183330faa31941c3825d16ea29cc36787c7088501665bd8059026a0574347405996f604d40168afd165601f45098b71080601645b984a116a2032c5718219063a37bc56385c1076a0f041e1882f0ee21b844c489931a3a2f3443289af1c2248e4157898c8b830c7410c8e5d01322cfc009907f046a2dd202ccb7b026a100c5b98b71165600b457e807d1fce005400983b707da170402c8771105e185468f86cf1bc6)) (q (ReplayFast.packedGroup 6 0x104c096856b18b22dda0dac219007d060e0c18b6100ce2dd40ce8b7d036600bc5bd882710222c544de8bcd036a085c1f5840d1e820dbc3df849d186e08fc75d41b580b22bf40178b7b00ce2dd40d9819d16fa060c5b0807d16e2284c5bc81b509a22dcc40889bd193e2f340ee89c713061fd44df8d251a3a2894357857b04d6135415784e92a0d1356085817b069513460d9806716ea00bc5bd807d16e24fac203cd33167d06d60d9802f16f6016457e8067102226f44e3898303062d8403e8b710fea35cc4df8ca908462d4473c91091a6606d21ccc2af09fa1aca10bc06716ea06745be807d104e2c546f083268307019c5ba819d16fa209c0c18b148367019c5ba8657033a2df47f3806716ea01f432b819d1fca060e0c18b76833b43bc69f8dd883070f3c0338b75005e2dec03e812103061324263816483073e0c42a86cf0bce17c407a8811137a2f341b9823f0e421c7404781b3021a0eb41d782ad0ec6184472d93a50c4105967c182fd075a0eac0b282b3200502a636780a882431b3c1f5808d01533e1c21b4067805e2dec02c8afd00fa2dc40c18a9b16a202a42e6806707d6103c0468b7d0a9220444df89bd1952327c5e6837106de2ddc12881210cd209bc44d8c091be6041a090c3eb079e3e141cc406796ee2a6c5a8807d16e200bc5bd84d516f220344de8c9f138a30747ab89bf195234740548183079e0e5402c8afd0846284c0a58f8316fa21543cf812107321c0c88482f3033a2dcca849065040a24441e284071d7233141f88066833b01f45b8802f16f620344e38983137e32a4509831108a21abc3558c09033a15ec0ec412196fa2d4403e8b71005e2dec5bc880d137a2f344df8ca90dfa284c32b86690cce04845b983110d921e0c2288217181217c407a85de8243195c3cf8b5100fa2dc40178b7b101a271c68989c5183a3d5c4df8d2519523cfc6a48b3f093a179c2f8860301ea2b1c3cd81210d521af43f2432789a20f3c2f18f8510fa0c9c75144d589aa060a054c183015213561e784d488fb0f3c20788431082368c83787f11b4902a65bb807d005e2dec5bc880d137a327c0c180a908ae2df47f2839888af0f3c2078821108230346d140a9805e2dec54d8b5116c201f45b8880d137a35cc05489c5183a26fc0c183cf072a016457e84231426122c0f08c6f16e61c0c22b82f304e106de6f083cf1f9e103c4178e5b0ca2194c16b81b68307060c54d8b508307181c5b9818308fa00bc73d8b7a8307181c5b9802f16f6016457e807d16e2284c54d8b510c122d840c1860b901a271460e935f0201060e0178b7b00b22bf458a860716e601f45b88a9b16a218247f38b7d16c22ddc59f86fd14262de43be87b50202204404d83ff03062f3a304cb7717e2052e6d58cd70295181e5bb878318de32e429c85430bad177e0ec8372878f1e841e343c987920ce41b3836306ee08da078c0f112161b12078d14f01e113de1ef8f8482e7215415a8c108267194c0b9407d82662cac03e8afd16ee003c09e8b1480fb13dc35383d500f913de01684f68bab0ab46e7450f845a373a27dcdcf1cf611b4835448b834a06a42ea42699a4a41d465492791cf616dc196838d184e0f041ed4119937a2f341b889c910ca26fc69283b525c610c41a5835b0a5204640bd82688737097c8a243259cfe373a190c82105810b0e6448f8316e600bc3fb87fd061e0cbc5718751043209b4367823f0ece027c1d682fd08c21c8204fc2b3055a027c008851310f60c92046c40b011908be8778e47045e1f3c0084267865e536a10ec78d105e150c97141f182060bba0ccc3f704e1056e8e4836e815f0df43a0850e80cf0b343f587010a9a09c2007c3ed010a26fc6928e0704120edc1a589c910ca26f45e689c5183a241c68e800f072a41e4218842f222e2b8c18a82c103e22dcc36485250f060034394874116ea2cfc0578067073502be0bd8199015e056c45888ad047213c464641f182f60edc509821303e20b0c1cd8199015e056c45788b111560a0410e84e908ea1b7a0f8ca1311c6238446f820509d21b7c23a8281015a38c2007cb79076e0e5424583ed010a26fc4de89c903e20d6c6928bcd10ca381c1a5898f1c6241e4217800f04ce02b408c8320891700bc5bd88111e062722166c7eb0fce0b3429781e683e32c544df89c910ca26f45e68d25076e00bc5bd87db03e2195c5f88f6309162dd45b883ed06b62f04874866120f2177c21741f1962a07c44138b7116fa122e30f8b7683e32c540f8802f16f617344088b15076e1f6c4df89bd139234945e688651c0e0d2c21d83ed131e38c483c842f21fe099c00780ad0643041c19088e9113907c60178b7b076e0d141f6842314262d8440891cd137e26f44e48d25179a35cc4328e070696263c217820921a608fc0f88267001e0c3c571848b146e13ea302c9bd1ae627147ab90c324be34e47a745f79736007c5ba45e996e6007c5c945c1820a0dc40d48cba8b573a94415454b867e554a2a2c1b9098221542f8453ba552211c3b483a30b3e1da43b3956f04060e8424680bf0be114d615786b28a2b0a543b441c383863e245cf4469a9b255520e1ce5b05aa070c32992df003e4f745cf87b50c124aec2348dd48997105c20a80110f821df461485670ed60e7c41743519d863b3400886c506a105be00f814307aa) (ReplayFast.packedGroup 6 0x4e5c73e838d11f624644b489af17824894630826b079a13a477340ef9cfa2ff406b8235157100760d6801d29c90306013802510fd000625080cb0f06029c015819f17f62f1c0b0818f031215c413f81a7101221541d8875b04ea4a0c077818d0a9220fc32b80f307d615d40c981750ee2003c06980c114fe46540a2829f00020adc57d8ad702064e8215bcc6515be2b8427284d8828b05148ca40c18942029c015819f17f62f1c0b0827f101221543c180cb031e06242b881a707621d6c13a928301de20fc32b80d3031a15241f58575032605d43b8800f015603048ca829f028b2cbc5b28ae70aae3d2c1248acb182a2d0c30b88ff028a33b40218e98853f0a7c57c89fb15ea2bec56b8249063a559c60a84d91f661e8c47f8d1d19521b9c08280b519da3fb423b831e853f31944fb8adf15c20e9468e84d881a72d5c5b38b0301a6303c566427f894215c4007827f178e06245fd875b075e141c144c7cb031909fe5e384a1033e2fec0b085710026210441f83a30882063213dc2951c920eba13bc4a104eb15c40094161900a05820cfc19f17f62f1c0c487d4833f12842b882b5033d09865b29233168504ae15683ab075e201417e943b17ae1184095421d8a8e14e43b5420195ea2bdc5f18ad6831b105c20a818c8027004c412800e837b15546ac41b18dae152a0d4cb6b16c62d945a792091679069e4b385e282c31b543ae8161076102460e483fd086102161e6843514520f0412d4059802a2c8201dc013174d00be104800c801f010461e803b1656016457e800f162a00bc5b98085137e349404883b525c60d241048543001902460208c3d005e31bc5b9407b801a08241a483b518dd00be01d8b2b005e2dec02c8afd010a26fc6928041187a003c58a8a131096024403d8149842600ca048c05915fa02144df8d251a3a0d2477786e080fb14b441b913080f712845a8404180b22bf401d8b2b001e2c54020809116f101060208b731062016457e8085139221944e38983138a307401d8b2b00fa2dc40078a131182230c03d8b75029213a41e1852d039e252421a83530fc61c0417c86b0829301ec5ba807d16e200ec595805915fa0214418800f1186271c4c189c51eae0bac0d8827103921abc04289bd179a069c0d4837080f7284c0178b7b00fa2dc401d8b2b00b22bf404289bf1a4a01045b98831001e23040a48ae3116a25344618b771a3a54244e3898300f606f428485a30d561dc428586de829308649108149069205fc27441bd906200ec595807d16e2016457e800f118623045bb804116e602144df8d1d2a12272443289c71306284c03d81bd167e1aac32b8f7307d614b40f184e908f614ca0dec6cf0f8a016457e8085137a35cc01d8b2b001e2c5439a80a326de1c5c20b8b61093a46c47b9407b80b22bf404289c910ca00ec595807d16e2284c2bd85830b022cfc0f180a30a5a065c1fa8270808320c401d8b2b00b22bf40078b1516ee019c3c188c111862de4020807b16e901063c186c9005e2dec03e8b7100822b8c0de8583167e25dc3a0851116a106f604289c71306271460e807d16e200ec59581bd0d561ad418a81c904e213c48ef41bd810a271c4c189c51eae01f45b887ed078e1faa020c05915fa02144e48865138e260c4e28c1d1eae26fc692803b165601f45b88a1310c601041e181e30b0226341e3903a80830c744a48435053e073c157804083773c7c10e873b076a3d1a0d9c1e712a906c63d0918483071b5c947416582ca223485b80db02fe4f8a0b2c89704d644b417a8374825b514c240409180ce2dda03dc6c70f8a168c4fc8769056a4dc42b292a51d26174c4cd406d99120ab472d40678f6a132c420403b80ce2dd403e8183025a2d8410b803b012a3f0201dc06716ea060c0968b61042e2df403e807b00da06f40488827162a00ec01c832680771ca40d881bd01261b1c10b83cf11de0bf4263803b066e149413a8277088902460c1807b00da06c40de806716ea04b45b08217036600bc5bd805900fa2dc48318b15079e487c4778a430892201c17e91030722131c5bc8261080d01b60338b75030604b45b08217036600bc5bd807d16e21a84264856f00da16bc2038b7880f72ddc0488b7900ce2dd40c1812d16c2085c0178b7b00b22bf403e86cf0f661df406e920f00f615742b3880d20c6400c4e28b15081a33b41e782c28123019c5ba8183025a2d8410b807d04f62ddc36781650d4213242b78091299505960338b7500b209ec0178b770d9e060c0968b61042e2df43ed8d87079e024c20681b1037623bc0b2880704021124263871d0722428c3aa427b96e6019c5ba8183025a2d8410b8b7d036600bc5bd82890f3a2ddc367880f138e260c4138b15079e04847c1827b012606c413f816484f7019c5ba86cf0fb601f45b8802f0d424cd4051857929962cfc92d827b1f463482144c02f16f6019c5ba8183025a2d8410b8b77101e271415b8f5705110ade0968b6100ce2dd40c18217005e2dec02c8afd16ee2fc41e7880f137e349468e8ffb0846284c90f82ad007e084c10d8e5b00662d4213fc4c70e4204dc13f947e85131b3c03e8b710d42028c2b78567167e4be43b34217a1de1b12096c18300ce2dd403e85cd0d360adc0338b7500fa060c2e6869b0512019c5ba807d0b9a1a6c0178b7b102226f45e6836f047e))) (q (q (ReplayFast.packedGroup 6 0x1e0c95986c90ed21d9c29d884704ea4f9c0cf956e814f160c81d87eb062a0494252815f0cbe09bc43686b5014e074489a9534824b160ca42903b09c6089426e40d5846a144457a8b0700862bdc40a89c7130627146cb8f570b060494132820109c6137406a9485044b44d43c240d580862c143c186c90f3a03541d08766840301040218af7160608d42888af5160e20544de8d7313de2bec4e38983138a3d5c24e84a504022c143c180d48403160c11a89fb0fd6057c32b8d6715f2176c05386b482bf160c3599045014d0356092804100862bdc5818235160e20544de8d7313de2bec4e389830f3a2c1436480d50df2089442a92b30bcd0496020804315ee2c0c11a851115ea2c1c40a89bd1ae627bc57d89c51b2e3d5c2c18ad70a4608049b3846d0f3a2c143b884dd0d92127406acbb30ece4f9c29b8be7086e2022021c0d5046a144457a8b070772049456b8043160609240af4125808601042908511046a2bd402687411576074440a89bd138e35cc6898983024a03d425b8e710cae0cfc2f544b78d4e2bec05089e92a421aca1dcc0d50086010411a851115ea14842798527102a01344e38abb1a26260c0e8812501ea0ee46c68afa8773144457a82351ce2195c2f8833f867e215206ac041046a144457a8b070a4227ec25b8815138e27244c188650a4e1d0429986030bea2aec57c81d11cee107c73880f70d6a035432b85730b0214041e684b9086610d41f583b9076a2c144238af30aaa3e0c0a94533938e260c4de8d730d4e2bec05089e9051a127457c85010c1a15cc7068aba8a4f08d42888af50d4e20544e38983137a35cc26986db160601042938afb014227a425685330c1a3a3c55d453395f61a9c0508235102a271c4c189bd1ae62be41528e771dca39ec89885c5022e14be869902e8a4f144430181ca896f08d429084b7101e2c0c4e28ced160a144457a8b0715ae0c7456b800d041247da291cad70a222bd4583898d20761dc43ce8b050d9229ba25bc6a70e8212da290c23508da124473d8af88a3f20a45794519803e2c12288c0b515e6103c42188410a222c1427f84568a2328b45824319902208d2143c7e70a5e1faa02ec319050d016e02e805a899f167c26740c18bea030224dc64909350e160388384813f060c04f427d8f9e09f2206c0f10819142e0388fd08a0f188c32a40178c46005a00cc623003113ae3118f3889b3188c293416b8c46148a007c16b001d1356314800e89a3191400744cb8c62003a0b1c163001d05a60b4800e899318fc00744af8c86003a249c691001d121633d800e890318ec007447d8a3e003a23dc68d001d11c6290800e88d3146400742918522003a22dc5a7001d016e02d8484871b0e3473e42cd8c0643f2012c0250599112687084ea888b177402c41df8b66077a220c45b17fd10de40386268183048c060438585c656aa13ec0950709008e011827c847716a411d4215804a0852084c7350211009e0138492882b0094238407580ea4f52206d17b08f9014e3648052853b1b449a4408f8d9e023a073c33901cd09561ef829c80cb019412a44078d9e10da201c7412bd10fce1bb8a8e867f1b3497f4133867e04ca0dcc6d303710546363815087c3366c16143d19ad20b0a1e3c637001d070e4138058800300040e143af800216721d5c0010b1d0e7e000858887270004a32439180020fca075c00101d50026000800880970004025438980024eea1bac0011dad0d4e00093e4866f000492d432780023ad217cc00107250bbe0008aee85b700045c342c3800228aa15bc001166d0a96000861c853f00041c8428980022e8a13fc001169509de0008b6c84eb0004310424780022d7211ac0011611085e0008ad283f300043a941f180022e620ebc0010e95069e0008b90834700043aa402980521c5a033cdcb2551007e3da80670efa20bc00f83e1034632e200fc1a70efa019c3da801f032a0fa416d82d508d24aec36a8dd50c81069e3be80670f6a4de441790070347210429c92b4833f2fcc0c182b300222154362851d0aca1dec2f84141809a05020c6c7030e023aac12882ee82a70bf41c440b39a3a0944127817703e212bc256825f04d624c44ac88c50b0a1f94a4284e90346054c24080cf016505de9af855e813f1da404f876682c34cd49b841458f5e097c4d5413587a20a9462a40ef902200ea069c00103ae0fca065c2170339010600f80408183372c7b084b90b86317a053c1cf0b5900562f385c30bd9000600080151016209c053803a816b007c4148040814f007c020800110520052015c1f9186100765948f13157d004e35586af0b0631e2000c135027a12842b8800f0002141c1c5828909fe210a000c4a1019600740008da50056029c2508571002609dc06990310b45004e00e84a10ae200046d2802b014e003c405801315f22bd457d8aff160e091c7a5803b15ee05dc4178de3160202d43ce8edd073e087205acad7063a52b4ab3888f132e1b743734013905e378c1da85290025007625085710cae3f9441f82891085004e053801d0026100c05a8b2716aa08d456f40b5814e003c2018013003a030450d8b2f16ca2dfc57393bf049239f451d80d107d60fdc1fa8edd0e3e12bc17780b52279030606080ef022e05145948b2d15b609246198e7d1f664e5c3ba838d12fa2a2a0a2c23515c2) (ReplayFast.packedGroup 6 0x2a9c2f345338bfa4a6c5fa86c526ae390a293c339012e4f6c40444cfa8a2068a266c7a1191911965788a431ed640ea1abc64d062a20344e488650ee20fd4799842e835f197c138419987ea06620aec9c910ca14b40ae406f9ae606ba00dc22d00e24d9402884cf0a4e119426692a900360d5c03745278126183a291c6c51fc6396a13cc4870bc9058e363872709823712007c163069e09e40074521865e200428fc53f11cd0d3e23886d50ecd099e397826723de1efc343834e8a37146452f85148a33201436a800f07611456156943b011a132ca0e45118d8e3cd2280c2b30f9a1da2254ceab0e061c0412884a881331e9c04c43098d9e1f1c18444f389e61d9a0fec49d03f913fe3b3871509e711a403b44bf904a1322084c109013512c625884531cf50f8e19783e31a3512de00f864c8967041408180088297032c0f8814b0c990f96414805885c70ca4171950087c70f8c25f434fa152164c65c412987c604a2184c47d0ecd04261f28747065e0c241a787bd0211129600d86d1098e21542354381832a1c8c83383811c1102de00c80b68927124414481f112ee1be417782090a3511ee49188ec85f30d8c1b3823105f100060008f1e877320bc25792e287431b343f7436b8d96123437943198d8e1ca44d942eb89a20baa18bc18502690c4e22d948285ff062400b822705d712bc03b413598aa447c015407588b60ce4a26880909a212bc3688077001e01d409a80df0cea0894075425b81ae1adc75e4225892611ec00841cb905e12bc65c41a58da6500a0c0c1cf0392096a0b9c4ad08ee3012086c0cd004d042e14a8c5880ab1dd44f54043808605cc57f404380861bf42888af5046a27ec020805515ee069458082250e5a1cd44078b0715ae26fc4e289bd138e34747ab8ced1ae6260c175810d15f627a424e8b050d9e1f1462c823f0b7a484c106810b18a21b7c3b88514821727a40858313131a40ec27490c302f9042e4f4812f0af616042598935052e079c05690c7039e042c0c0411f852a09743b4876f00361e242b3816a821b010c02a8af7044a144411a880f137a2f3439a84c10396180c08f810d214617bc42a91f50d890bae021805515ee08942888235101e26f45e687350cae396426081cb0c06047c2f7810d81ea04341b993231b210896582804300aa2bdc02086cf0f8a4dbc18c871715f626f424e9234834b010402182350a222bd402a8af70e4e4fac57c8811138e260c0d28e8f157608941808b04844b00d4026828d15f5069602a8af700864fac57c86c70e4e08d42888811137e32a42da846d137a2f3432b8e590982045438e8603047e072c1b980f50a890156582823509a614443538af500861bf44fd80411062007c5838583102a26fc4e389c91952260c43281a50cae197c32d8e591ee60fac10087711e56015457c8c190bb61ad40e783d680ab010c36793b9003e14442cf80550b2d080640a89c51eae4d6c71f83150929069600f82351a662c1a0cfc4b301b6225449d415fa3ba0802036c5831a42057c18981c90449010e0b98aff160a007c5838043160208d42888af5101e271c4c189bd179a27146cb8f57160627ec020806d014e160c3ce87a1033e03d4175865705fe057c1898200833f2c1400f8b0700862c0411a851115ea203c4de8d73008205cc57f8b0300da27bc57d89bf1952306457c8be713f627146cb8f57138e260c05387a30f42160c269819f093a15fc27181a50cae17ac2fc8596834b160c690815f0626072471e8775004101b61d0806d0f3a0692036c04102e62bfc11a880f137a35cc4e28c1d160627ec679870100da06be32c8462834b2bdc020882915e605cc57f8b05003e2c1c0218b01046a203c4de8bcd138a307458189fb0f421e8c0d2865f1cb21964137831700da2be4382836b049e39dc73d8477216e0a020d2caf7008220a4579817315fe2c1400f8b0700862c0411a851115ea203c4e48865138e260c4de8d73137e347458189fb035e27a42568211025a066c0d28d60825b13c4496812d17bd084640789bd1ae627a425687a3138e260c73b8ee5083e44c486987dd055e13c41088296835f2c1400f8b0716061e8c3d0817315fe08d42888af5101e271c4c1804115f60c5c57c8e77083e3a3c0d743a195ee01044148af302e62bfc582801f160e010c58082350a222bd440789c7130626f46b989c5183a26fc4938b03106204bc57d806d0e021c343ce87a1062e2be473b82eb1cf611dc23f841f0cae13c411c88ad125205e42d542eb846a203c4de8bcd1dd101b6020882915e62bdc1d0849d02e62bfc582801f160e010c5808b030a222bd411a89fb15f6033c57c85fd17ea396c3c5806c819f203c4e38983138a307473b8e7b08ee107c258833f127624cc067825f09d20baa1d0c17315fe2c1400f8b07046a203c4e3898301ee0102036c6510bea4b8c6b384ff00d90cfe258893512760a5c126825e862f17f43288bf525c6396c3c5806c844b09ac100c4e91c79067e2f88c5f19aa195c57b8e45157505ce02083170a3d010e28c8042824b21540b98bf51f05010e0218aff160e2c0c5828885076a2454579851115ea3edc6e782df1ffe109456b40d58de61be43a08a42808708d42888af5160e2c0c4fd80410d4e010c57b8815138a26f44e38f571b2e35cc4c189ef15f60354053879d160a)) (q (ReplayFast.packedGroup 6 0x10c020881107a226fc4e289bd138e347460e89830266007c8ca8281105235cc5e680410b662c4c0748b1b0cb227a409784d3066901ce00981eb008601cc597800516320edc099801f171e19245bf86cf008216cc1a183a700f2167c9548357017e02e463f80c123a62b2a03ccb7f14362d944088659138e05744c1910680e704cc009800503d60d0c367801f0c92010c02080730b3e4aa41ab80b9017e31fc8ca80c109ae203c4df8d251902272443289c713063474425828110522c3c55e820100f1030607686c080f3160c0e88a29018201e2039c133002600140f586490086010440889bd1ae64654105801306861b3c3e2801f008203945f389e9093a08f412b8c591c0a1d9414a811f25763dcc03993dd02d5082e40889bd1ae626fc36787c5003e01044148b1301d227a4105860d093a3b4c7028e7486af2ee436787c50082080c90292bb0ede01cc2b2816a850320a458f4133800a0b02058ccdf01623d8a002c133000909e640889c7130626f45e689c51eae26fc68e86050dbe514c1b2425798b21f1412b81a30e2d096632c93e8842719646994005894200120d2d35f183e2f02002c0050c9901e62f086b303ce06ba002c1eb000a01e4250865125c617f492980411cb6136429982fd090e12e4308407984f201e42508b3280f301e4009864903d6494c021804109422d1c40789bf1a3a34dc4e38983138a30746cb8f5717062e74a8482010b062e5405384cd0f4605b60c086b480f300140f5925300f22ee43e282fd17e6131c09b829d0346096436285990bf2279a03cc64924a6001403c85f9034a195c81c4079968e2e7440789c713062e0c2c18d3b0d69001600284a10c99001603c81eb24a6004c02180410c9220444df89bd138e34745e68983000a0c341098b2916ca2daca848b6902da2d9c5078bc103631abc35580f70b0206020b6c1b102da2ee2109c21304f312845c6412d902226f46b985d1095a272443289c7130626fc68e812d091607246b04213894207ac13c80130c9220444df8d25290201041098079000a0c344de8d73025e17444e38983179a271460e8d1d09a616cc5998335172909e60f58041042619240098811137a35cc00285d1093a010c03c830d138e260c5e689bf1a4a494c0d88b8d1666212c1688b8d1a3a48947ed860d20962bac39a804d22fa278c23685490dbe0d5c3b98bc88427494c25e41b18c02010413c87c50d9e3164702811e800b19240098811138a307403c81eb24a6010c0208657039a06b418686590cbe196c5b28b6904f22d9c9af8811137e3474a848a0f139221944e38983138a3074269826b04e209bc6318375184e1b7c104821309321c04660879d047e06c4140800508ea11240c083c328ba1ad2140ca0f050202ac36a82a886eb272443289c7130613a43b981e90a5a073c1e1849f248109e65dc8f7304f20bf2186d195008109e613c851d17e901e60f592530082192403c827f05b609dc1448f4b03e2193436787c5055339fc72d40798c9207ac9298041101e271c4c1919500f20aa45928eb716690aa603c864903d6494c020919505522d0c6998b8e855301e4009864903d6494c40789bf1a4a5204020919500860aa459e8d3316d50aa640789bf1a4a212c4e38983137a35cc5e689c5183a347492980410b6627a409782d1093a0aa46998b47061a2d1419ac4ad244a040c0968176861b01043678c59040e08fc2288f13244a040c1b7840507ea109c29a42a9969244cc82284a303ce0f6c0cc815b055101e6009864903d6494c40789bf1a4a52040209195138e260c4e28d971eae34740218657039a06b432c865f0cb6098459e8b691096160c35a81cf00f22d9c05384f103ce08063b98e3680f3004c92988310dfa18045dc87c50d9e3dcc10089e51cfe01e41ce83a30ee20cd42f942d1839e3632154d22502990a4e413948e826704cc07241a58bce17ac26381a50ef5098e412803a844f1b5428b8766801f003c0b487b683d712fc1c841d5905207520ebd17b058106464148b0c82470b1427e82f7290903a60208659163e34cc5874013a60e004a060c5770cb61aca045c815137a35cc4128b4d16de128c33585d0803b2cb44088e730039004e416801280a30ce407985551cfd004e0098547061a0144074860d02464a3410485bf0b9611b49d9405180a21574324830d0082004c2a38e5b0ca2155c1138dcb090e019c29e849d018220544de8bcd1ae61d142a0406780ce0102028c55d25f6004c72d8051018214cc160406789b2159c2b48e8880a3157432485470192320c6b98041102a271c6898b83003a2b3ca898b6880370fac7ba8d10802720b40094019904a05c2009c01301d2396c1608339259d004e00985570581004e2ae80130b8e3ddc2a3830d25f6192440a89c7130626f45e680510ca2396c264801900ce075c00d858b13a5019e9ed855f00cd004e2ae854725f6192440a89c7130626f45e68051099200640c885410026196415481cc80334bec18685bf0ca6396c264833902664a6c0f5808b0a4e0dd40eb826305260b4462a8f75082e0062113c367044e0e4a2afc4a509b2024c2b389e68aaf0c343288e5b0266155a2aecc4709910e4e1c983668aaf0ce49f98393845a0e4a2a5c6590cba2dba0c8c191163d151e416864c8053168c3e280288a870f94020453f8bd6) (q (ReplayFast.packedGroup 6 0xa4059800116be28bc002880f137a2f344e28c1d1eae26fc6928d1d029e134c353935f04b60ebc75c8eab00b62bc41968b0b20ea0cd409980ed061e065c1fb8371023203d407f828b004e0e9400886e30ee20acc10482e51b9d0cd640789c5183a1c047558f57137e34946548cd309561dcc01186bc865b00045af8ca90a1e300404b425b80262e4c00280290002203c4e28c1d029e023c5cd935f16be28bc4e48865137a2f347ab89bf1a4a347426986a70f42096c07683f7072e0d6c665837108660b1c12780ff0fbe009c36f425b80022d7c83a802d1615023e0098b9300022d7c00280290166203c4e28ced1eae26fc6928ca9029e1304367810b006e2c2c5788219242608fc390879d011e395c376825b15a9053e0098ba4829b10cc9398430816702cc009803b00022e4c5d28b6f16be20344e48865137a35cc5e689bf19521a9c0a68605143a1dd43b9814e840315342a78f40829f2c8c59c8a2f1a22491c719810303ce07dc45c8891249e382c06d85b6829b004c5c980b3029a00ec0008ba516de2d7c40689c910ca26f45e689c51eae26fc654800509a61a9c01d8b39145e344492385c1029e1dcc210414d807600045d28b6f16be20344e48865137a35cc5e689bf19523474861814c81db09ac182806101d9053601d8b39145e344492385c105ee12d418240b380020014014801316722e945c9820100762dbc5af880d137a35cc5e689c5183a3d5c4df8d251952347451784d30d4e0cb45cd83af0e0222849af8eab18da118c02d92790b820534227841d01650cb61ca803b00022e945af880d137a35cc4e28f57137e249c6548b39145e001426986a7090216847f6832d029e19ac3028a1d1e8213a4081855311560564312432d8d9e00045af8175178e16dc11d80d91615080601d8b6f16be20344e48865137a35cc4e28f57137e134c8618d73179a3494654803b145e1a9c1008b9b0f4649e42e0826b01da10749238b0b07d60ce42048dce82670a1c099430584e209ac0f384e91c550bce1fd831512924774143833c856b14c42da426995be538490940bd84d226fa01bc4c10bf600dc0dc87350d0e184c2d285030c6a0bf405e83051ab20eca11ec64d171a2d64582880d137e34746548c27065a1b7a076c95301d908ee19c83d50baa0442085c6cf06720f547a2810b10aa0ad46974005800a022e009803a800b00040098b5f1cf60014014823d0d921e0c0098ba5169a20344e28ced1eae11b400686f301160824364846d0de62ce43948af1063a35bc136827315aa08fc26d85ff04761194154cdcb236e33aa141cb2310521202002c01316de00045d28b4d101a2714014823d000a2e6c3648783183a0a0c9f392b70ecd0a0e0098ba5005208f400286c90f061bcc045c1f92b1a373a002c00116be00142408e7b16de2d3440689bd1ae6122c37e8783138a33b47ab8b3908da0034288820915e2022c18e826d04e60bcc26d84950fd500160008b5f101a27244328b39000a3e44591872915e2445c27d8b0a800b00045af8b4d101a27146768f57137e32a473d86c90f0600045af8b3908da0034288820915e20c7413984db000a11920e2cce9094e071211ec0130002084e15e942084031bf424085a10bb107ae1358161879a13a43f3414f88420f343ba8133870e1faa085cf45029e215473582b5111503b62748585079a1fb2074c673020a32ea072c4e908be079a05fcbc709e502d62e082f7073500a65d08013904a1202002cdcf0b6e08cc77d40018026001405a82b703d6000401484910c9a1e0c36480d50ed21e749f58492805302d4324800503d6000410085430d921e0c01480bf0b3e081c1b580e503f102fe0f8827f0512010416d8f4b04ed00a636485010f8a00a45f9818302c102d60028013017e02d4248880f01da1e0c364897701aa2b6c3b4879d27d633c459840b5817e004c002864903d601045968b25102226f46b980b5166227bc5f38b3301d2135a05ac1eb017e001407687c5026602d458640ed966602fe00981eb0086001407680bf09224fac08582010f061b2400689770412203c4df89c51a4a33b47038b1b163e080e9008ad882173c7c3c68e5b05be173a05fc0ed002607ac0218005040202fc109810b040602d4364880f137e349464089c7130627146cb8f570f06010458d8b0f014e1e7429d86571a65080e40789bd1ae6010441488231635042e0f580b5040500a636487c50ed2168c01491610e52042a101c01303d603b410080bf042600143c186c90f8a1da42d18041161e082c5f38bb92bd6080c72d8651054e05ac2b29370842708040f5801f01da0a0402040bf83d602fc020420b84260102100c0ed058104ce36482a881db0a0c00240e9a4a603940fc87b881cb1b243c180411cb61944156850b2b1a297c246816a81831444a8a40bf8c924652039c3ef22c900160f58073000a150a039c00503d6010403980b990522c6203cc0a70f4602e2039c00509ae001400980730c9207ac021804100f204cc1a1880f137e27144de89c71a3a349460e8bcd130634dc42591951a3a007c020882916362c7c5e080bf01722c3a05fc59f008219442fa85fd017e05ac72d878b0a463f8c2f58fd7002102fe2fe80410ca205ac2fa859f0dae202410184371ca61dba05cc583040213340b64079800a004c039864903d6) (ReplayFast.packedGroup 6 0xdc04780b32326042c03e8099101e26fc68e8d37138e260c4de8c9f138a3d5c6839065029e17340cb880f138a3d5c83289bf1a3a34dc4e48865138e260c333866902be19a4333880f138a3d5c8328827137e347469b89c910ca271c4c18c1d160633cc6a4805b05e6097c0b6893b0b0612c204cc80f137a327c0958b5480fb464c40789bf1a3a34dc4e48865138e260c4de8c9f16b62e3c5cb8b07013217347678c9d1a4a32a468e866724f2306403e92d503ce0f6c49a84990dbd02665ad880f137a327c4e28c1d035a2dac3d58db70131042e1c88037011e042c3cf8825104e02d458d410b872200dc4128827163e02d626884af25c62fba04cc80f138e260c4de8d73137e34946548d1d035a2dac6fa91311fda4b540d980b4811f00dc1c880010d9e023c04c800b10a61c9c394880f20c627147ab80e50f3a20940348b1f1e0e2c32072c7830ed21d9c52193e7001902660478005000202645938b35165e00dc367839102162094413813b161a2bd408a845b01ca1f243e38011044a05a41e384af0eb21d8c23892e305fa044208ac80d138a3d5c83289c7130626f464f89bf1a4a32a468e8a03039a2ca479d8c0f0fea442401f821b0731042e04c80370d9e0e443ce8827161a2094072ce7f09a202fa059c02d006d026665080b3011e00dc0028391000202640728827022a05ac58c810b102227147ab8a1b07f23b3c0ad91351cf505ae08a80e5011e02640598037000a0e440008825027605aa0cbc83b117e44c41fe83fb0af607aa0b5c0ff1d9e20344e28f5720ca20dc0adc6690cce195c40689c910ca26f45e689c51b2e3d5c4df8ca9104a116c0b5910902b505ae1b880f501d617c485181fc822b03940478099022a02ca0a7c037072220344128d070276053c40689c51eae41944df8ca919b2271c4c1816b107644c41fe83fb03d505ae40689c51eae41944df8ca919b2272443289c7130619a472c815f80fa20dc0adc3cd2a4904560028391102226fc4e289c91a0e32a47ab8865022a4e2c7674115806e0e44412813b022a053e333857b117d04568328cd91d9e19a472c83f90229039605983910f4e1e943ce808f013200dc3678811137e27144de89c71392053c6928d97179a260c43280e507f2209409d8b0123e641e4296823f02321c845a1849d0b061374271824308f20082072c391011e00dc3d387a507f2209409d80e50eea1dcc3ef8433030203fe1e889fa81cb0fe468e87a70f4a1e7437e90e102b60394419913124f2332c61386df06e208fc16580270232060407f808515ed053e05983910f4e1e940478099006e26fc4de89c7139232a4692898310ca053c5b283f9104a1fd486892470276270c83c8b00829f26fc6548cd9138e260c1c887a70f4a023c0a787750ee61f740b6414f8722023c4df8d1d21c2272443289c7130626f45e687a70f4a0fe40ad88332262309c36f83710596009c04580ff04d504ee26884af200e2fba04cc0b3011e00dc1c8800116aa0264095ca0b07f23b444088a770cd227144e4802d1eae219457c9065022b14b404283cd0d2502660008b55016600040028391006e023c04c87a70f4a1e7450586fd07f220444df89c5137a271c4e48d1d1eae33b45e6898310ca045459d8c3b048609ac0af87df02b6039208ac0370d9e0e4400084c10232209c702823f1622042c13440e58f4e1e942c193670486020c468825323e502663678099169d02d60c086b281331e743318827162239fc40689c910ca26f43d387a514160fe441287f5017e0264135817501ca13a40308278816732840008b5b171e00141c880b313e220444df89bd19522f349648c49104a20ec07a8c1908b6195c85a8b48816702cc000808f16b620444e48865138e260c4de8bcd138a365c4df879d171e289c01b86cf0dfa0e449648115047e0bd43908119093a2d248f2953d016a15f41cd8f2b0cd244c41ed4115a5920dba05acd1d297902ce37e8005035a2dac4088f41137a15645e680b4811f00148c98390806f00dc326408ba262441c0f1403785820e44412803700d30ee42688ce6806f134425792e3105e096c0008771047a01dc17092e306723a5c1b34005800a1204009917b02e100160458037032e023c0028d1100d202cc08a82b9173643a45784115800a023c141806881671b243c185fb21ee1c9c26081150f8e14942d280b3091e05aca304069858200de0cb808f000a00dc3c186c9027608ec0a79457037a0a0c24087830bf601a47c18dcf0c9e215409540698d924b8c1ec848f00d2005ca60403797422ccc5ce8037000a065c2fd8b95101e26f464f8bcd102d00de00281970bf6023c39381150b4a123c17e92e30e4e1304363803703fe0c1a141c7410985096e0008b58832f022c04780050052065c12d8b39102226fc4de8d25179a06ac3938741152506ae59180530a4a06ac585425b8572065e04780290d921e0c36d800509a61a9c0008481047604ec0098b9b16722d7c5d28b6f1616203c4df89c5137a32a46928f57179a35cc83a85c11782318413589531342053c3ce8421056a1de42c29484829f1b24192413b811e1b243c1823b000a1c9c4e58525091e122497184c305fa290c0884133819204ea047c08b011e004c59c40b388b612142f3408f811e02cc141411989823aea059c2b9011f004c5c9808f1736))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc5c78b55102226fc4de89c7195235cc4c1838b00f5023e85b8c9d0e0a05940ec81d11bd611cc1e6843280f716d45978e7704c22d9426986591e260b4462880310a5d007600b800507aa0ce40798555071601ec007808f165a001400b801f00822cd473b80c9101a271c4c180f7012e26f46b989c5183a3cfc592801d039a2ca404181170d5e553c598817b26be0b12047c005002e0f5419c80f30aaa0e2c03d8005002e007c0208f3f06720f541a2808f102226fc4e289bd138e34746548c1d1ae6260c2db80c9012e0d8c10480910b6a11dc2db8cd91fda35cc79f86e1016602dc5b580f70eea033c0f48c9c816f35cc32c8f1313d23b941688c6d21a601bc06d8cf311261f740a440b39e7e2e5c5b380f70eea19644f4817d0115024600283d5067203cc2aa801f00821b3c0418b3d01f60cda047c00f061a0012041c3d5000a0ce4079804100021b3c5dc80a300a213ac11b407b87aa001400b833901e6003c0008b2700f6001400b807d87aa0ce40798555071501ee00f880d138e260c4de8d73138a30745ad8b53141601045a786592a9e3adc4f4812f28661274081803716ae04b40bb403780822ee430080a318b213ac12e401b85820f5419c8edf1a3650a40c48134802f2e3400082c116b239dc06480970412309c3b88ede801f2d0400294fd19620b04005c75f00820f5419c8dcf05ae4b347ba8c55082e005c05b40058016098c0598037000a00040078b5f161620444df8ca91a4a16d4236807a800b002c03e8001003620a4002401b84c61f6c4128a2f16722d7c5c98b0b017a03ba002c00b04c6002c1ae800b006e001400083d50672006c0078b3916be2e247388e7715aa032404b93d1121e0ec46978189043a141a00dc07d06720f5400587db000a00040078a2f16722d7c5c48b930cb6197c4088e7b1cee3cfc4e389c908fe03244c18865012e0d8c0618209184e0f6c25a927700360744487837d15a9003e412800b811e0d4c01b800f011e002c041912100fa00dc007808f0016020c831873b104e30940d54083800a344401b807d0fb6000459189ff161a2c4458b8af3102226fc4de89c7139232a46928c9f179a35cc4c1886520f241d48f9837101d208fc0488b1b21d22f041278ad901061cec41d8f910f52134c01882c90366090a041c8111392219404140918f6619fa007c00f012102662ad8144801f00dc03e87db000a00040078a2f16722d7c5c48b93102226fc4de89c919522f3443280991736031c6888b23096a139ca4e824f022a03741db838c81bb3fb406e4115839e0eec21840dd882a0f6c61340c7902226fc6928ca91a3a28bc1ca815f1616442496a88b524f2081204cc03700fa0cac0ad816b27bd003e000812b01ba003c688949109ae20444e48865137a2f3407f882716322bcc58d836f096a093c019400f800204ac40889bf1a4a347407f8395001e2c9c5978af501034b5404c400f87f20014427807d01ba04ac3ed8115010200dc03e877d001e20444e48865137a35cc5e68c9f0fb603a460a8371178203d4041883b0f3a0d3c0c182fd05223a5c06340838cce19a411c8083113a23ac0a681d102d9020640889c910ca26f46b98bcd193e26fc6928ca901fe2e2c5818fed01d20dbc1b8910920f2079c1ed8899119a269c9108df102fe20ec0ee8081029e094a0bfc66902db44b473b4115800a213c01b807d0efa003c06e8001025620444e48865138e260c4de8d73179a327c07f87db16aa2d5c1b88c15096a2f0408a86af051e20ec0e481d10ba21e743d48299069e060c05541159392219432b86670cc619a408a8239169e14a4508889d08b64b8c08383c70faa11c405540dd8002001440889bd1ae62f3464f89bf195201f401b816b292234443ed9193104e2c640748c1916260374587416b806e01f43be87b30d9e134427f412b806e01f40af924300fa00dc0af8d11000200143ed815b29220d148c98827163227fc58d881121d226f44e389c91996327c4c1886504a249e425a8115107644c43d481810255045633386690229057e3be800f07aa315426884af2a59056e03e80370efa00143d986cf0612483c1a7876908d2372c80384d109aa132c05f84ff05560b4c153841b06ce004406f946b031606fa074c66301d220ec7a090c305ee0a3c1cd414f8006041a0a4c94b0b0d043626884af0b6a16dc03b82bf0219030e0e7817f018610d4218895305da09aa095c33d040a4a1a08ac083030223ac0a640b5a6f20baa03ec391104a01f4048c3910386023e05a803680fb0e4403e808f104a01a4921408f800a00dc03e81110f3a0004005880f139221944df8ca90f0631bc0ca83b50d92023c1c8919301222094413806929222c7c4ff8af307d2442415f82d505be297c21287d7088a0b9c157924082231e0c63781950d921da43b382d509e901f601b8391000201f45018b27166a2cbc412813b15ea042e40689bf1a3a542469288270133052401f407d811e00dc0028391000202cc40789bf138a26f46838d1d19523d5c64f8d372326042c03e809902222e2c5809109022a20ec45f87ab07fa04ac2bd8271055e0f3401283c11989045640789bf1952349488489c910ca27147ab86670cd220dc83c8115062a432414383d6822b045489a85b482571604920411593860f34a4283c106f5044600080050722) (ReplayFast.packedGroup 6 0x3fc02180410092442441490990b6a00945978331007d009640889bf195201048ca85b51052010c88487c50dfa271c4c189bd1ae603fc00f841f00a22e3c58c80f700da2d944188811137a2f3437e85d9139221944e28f57226a019c1e680850332109c0128cc480db03dc2da865913d248cc62880310225014640889c71306465420f89bf195216d484c8e7722121b3c69280ff1fda11dc198884b03c6018c01189a5102226fc6548fed138e260c4de8c270ee21ddc3b480f7053609ac125888280931b3c3e2801f1022271c4c189bd1ae627146768f5701fe01045a98b2716aa2d6c4148b1100a22d3c5f9804900ce0fac7b9918b0d8a061c1038137098e133a033c7c517e61b3c66580a9047e0ac414e820680a3007c5ad86cf0f8a010432c89e9093a316438b823f04d2332c39a83f51676128c03640498146046411f8268806f0124007802b000a010c0208001102226fc4e289c71952349460e8983006e096c66c9109232a0b041a88b33171a2e5484c85b5173a107c4258fed08ee03dc2004037902226f45e689bf19522d6466c9195006e2ccc5c68b6917820402024c00f000a010c020804904b620a4160835114462e345ce8f3f1cee20445a38c3f01b2035c4df89c51cf600d468e838d19da11fc1d48aea80931bf4007802b000a010c020800116b200de8ca8a2316662e345b48f3f1cee39ec84c88110cb2036423f84770662271c7a08cc513060f0477281f704023a1a015c005008200dc3268005008200ac01bc13d03a900ae1608005006e3e4c1f581550d0a00ac007804300020d445fa85490ada204c4df89c5137a34746548c1d179a34dc5ac9109173a2e345ca950906e24d7c18280f501f217bc2ff8ace806f00ac007800500861a9c020800103ae204c4df89c5137a34746548f571b2e30746b98d3716b244245ce8b8d16d22e540e285a126be31840768b3280570014a6481ef0581002ea7e8cb10015005e236802e801f003c0028041002e019c03e83e4803b196c0d74017801e0014020802b006e0f9400782db000a000413b82b707563a5410b83d50672005c316828905de0c7403387830d9203cc6df801d0aaa08240f8809f049233d413683eb1a3100de007802b05b600140208001048e0adc1d581a700a201bc1778067003e0a2401b81f104920b0c0d280490eea06c44bf8d3511ae16d436e9212809307c40d2827702e6092418e8e952ace1e847d98105096609ac1068869009100de007800500ce010401583e5000a003c0d3805104fe0b6c020800104ee0adc1d58e95042e0f5419c8d93010603cc2758097006e12ec06f406f801e09dc01582db000a010415b83ab1d2a085c03383e506fa0014020800107aa0ce403780f327a20d843b8855507ce141c111822701bd01be007837d034e000412383d506724f441b080c9041216dc65786e080cf003c3264051801e0b6c00280410002091c13b82b707563a5410b8c07206607c42c1828902de02c2015c00f16821932010cb5721d22b7a00bc005000205ba007c005001e01040008017003e1e0c364801d00420144015880d138a26f46768bcd1cf611b400682090462274c4148b0d04062c6a028c00500820084000800f002e1e0c00e8d41003e1b6c0288053101a26fc4de89c7124e2f346b98983232a39dc73d846d0bae0034284823103f251e426989e9025e3b9432c8d8d08a6066c05685c50c4a05ec241882902b222cc4984051800a01040108001001e005c3c1801d1a821b241a2839507aa0ce4280805101e636fc2aa8011102208ac1188e770ece027c28e8513137e26f44e380ab0192142467a8077124e2f344c182f907d605d408b80db111a22ac8ca80670d5e059c31240678cb241b2010c001000a003c00b8783003a350400f86c90082282c5a98b2716b62d5c40789c5137a271c7ab8d97179a260c010802b00a62c44a34898f2aea08c43a0800d18762cec23684dd0dfe029a015c3d5024a3d12010c001000a003c00b8783003a2d5c6a0801f164e2d6c40789bd1ae62f344e28ced16a6282c0208b4f13d204bc32c8c61095a01bc464947706be02bc5888adf07aa0ce418e81f31b7d007636487c50b4605443b4829518b246e423093e70552458200bc2c1003a005c12d800f197a050c00285b50b6e11b4064802119d6372c252853900cd008619d8da7236d005e1608017003b096c00783d51e3e39dc40880c9138a025c676820904622e545ce8aeb049213ba00bc00f04b60b040028e970d8e35041ea83390c02202404b833b026a00ac0628f7504fa2fd2007c0050082007405c801d001e001400b83450082000403d8191000a010400f9195102226fc65485b508ee271c4c1841f0b6e33647f689c910ca26f45e689c5183a33b44938f3f106202442e68021050203dc262935f019e09c411c8701011e20a445689290f3a0fac0bc88470cae16aa010c0050082107c6548fed1e7e007c3e280b301ee1b3c3e2804110522c3c9b781190e6a08fc14a8ad906de4aec74c85bd07ea05d401040b3963e2d244c7823f0231024640889c71306107c4df8ca919b226f46b989c5183a02441408829162619640978103042205da048cca90b6a11dc2db8f3f050203dc2768f1313d204bc1688103033d01ee09c8040803b003c0028017003e0d14020800107aa0ce40798555003a)) (q (ReplayFast.packedGroup 6 0x104000824701ee107c0128783001e010c02486db00c600dc09281f106222f04228800880c71a9c161827707563b940d885811e5e0bdc1eb87e680470094002800f0086007415b802b07820e540008247004e012414486a705861b6c6548c090b6a16dc236834700de07c4031827f08f211bc0f3820507ae008c471824f03ea0a8403f84f11c7e21742544063804a1b243c186f3001e001402080010e8203540448a5f0a722fd47928506808f000c0f380851132066413881d1020e092c1b6403383ce08140cc827111960dbc122821e8057193400ec01d004a001478f8195076a1e3400f802b001e010c020800100661a9c28388110a52347c4df89bd06a232a46928d7316b2442484c8b95069206ec5b48aeb13d212b410a4033803a00140208025003e00cc5c1401d8002003c0028043004e20444df8ca90082007459385b508da271c4c18b3501ee158484c802b166226f45e68d25004a2ccc3c1800d04120d2403c80470321014614b8066808f20444df804116661b242808395076a32a48848dfb140626f46b98bcd138a30740238b2900ce0494362890d059a0f1459282cf058e4d6a023c9e9095a10fc0f0818c803b003c0028043004e20444df8ca9008200742da846d138e260c20f8dfb1a4a4424a4089bd179a271460e802b004a1b6c4188047001a08241a483c100a2018c07b83c11cee034420f8bc1055e0b2477286b51d56109c14c40639022271c4c180f7137e32a42da8e7701a237ec4de8d73179a27147ab806d0bb2019c89a81e680a300140078043004e20444df8d25004a32a4020801d0b6a11b40159481008e0034104834907820ed470387830d9239dc06889c71306107c88489bd179a271460e8831172e2c7c5e0850100a23aac15d854905e2004401180f308a20bf2028c09900621abc35585510301011e40889bf195216d473b80d1138e260c20f8dfb2212272443289bd179a27147ab8927173a03dc5ca8bc1105209c413588ad02f2018c04582af1792196435a91350a620a64214859080431e745d9401d804a00040028041001e010c0158027102226fc4e28f57183a271c4c18d2529022d5c5ac86c90f062d6c6cb8829162200746628209001a1494023879d0ece027c5d993e70a6e0bf43a092e3075a0fac01040478e06029ca6e8741167500760128001000a010400780430056009c40889bf138a3d5c4e389831a4a52044de8bcd16ae2f045ac878316b6365c1da83c3078203dc0d886570cb2197c5a782af003a09bc09286b510da0744215842715860a1c2c890e906de0b3429880470dfe137c59d4027800a01040139194806724540ea402b804a1b1c019802b1e3d00ce40889bf195200cc02885b508da01bc59940798cbe0e5c3574067913209c4083918080a30014020800f008620444df8ca90066009441880510b6a11b40378811137e32a4884806680df0094363800f000a1e0c3e280c10019019e40889bf195216d44e38983083e33644de8bcd138a3d5c37e8b9d01ee17642369135079a10b43f38497168d0146002800f0086009c40889bf195200cc66c9109137a2f3469280250dfa1b6c4188b85170600dc5b1922500a220444de8bcd138a3d5c4df8ca90c0a17642104051856a0f5c1e08f78806700040198b59006f0094363800f000a00043c187c50b4643dc9f3851101c900ce002800116b6009c5a98811137a35cc01286c700822d3c32c820b0ba22cec24e87271cc21c5a015c78d0701009e0028025122a07540204025804a001425b8025034e00cc002804100560b6c00082b7001e010c14481f1048e0b0c0d28049004e25f420f80f704d600dc0f18305195e3fb201bd509194a212a013c247009206941618d1d19520e342729509181216d41db84e9004e0cc446f824f0dd100ce002802b004a000400780430066001401284b68067091c01988fb12d225f44d78247056e00dc024c0d9078639f201bc2db0512010407b841f006e1bf40d382c3106219343e285d920ca10b40b0827f04d604641fa8d8a806f0b6c144804101ee107c37e81a7058620c413b83ab1dca17442c0849d0c9a31642ec823f02c20dfc1b74033834e0adc6549109183230242da827f034e0cc46928d1d1096009c37087710c9a1f143678769053607d411f82410e321cd41774025801e00ac0028001004a00da00ec2af138e260c4e28f5703ce007427886b100921faa012c01f0086010440880ff137e27144de89c7139232a44938f57183a2f344c18865004a01448848033165e2dfc5c78b8b1cee107c07b8bc1213216d411c8271116220a40bc806313860b240d890970bb6093c32c833f0e09018e1e08cc5041e385c14b84550c4900ce40889bf195201448848d251fda00cc73b85b509ca0f2c4ea80a4806720444df8ca91fda44244e38983138a30746929195109639dc20f8063213216d401983cb134a11dc613877701ee100453d83f50496332a028c811138e260c4e28c1d1b2e3d5c4df8d251a3a2d4c5938b5516ae2d6c425807900a220444de8bcd1782272443289c7130626fc68e81cf05a214b41e186b5086a03dc1fb87e10fc609bc64e86df18c61262028c811137a2f345e089bf1a4a212c4e389831a3a03dc0d8865f003a09ac15783750d6a16442248429085642dc1a54049885210ac0ae4025902226fc6928ca91a3a) (ReplayFast.packedGroup 6 0xd3436e8cbe80c3132402cc005161603bc4df8d25195234745178001084600ac5af91091cee034473d8331105200fa023c00515aa2c2c07789bf195237ec0158b5e805300041bc84af07a500160148005104a011a017c001076a32e41a4848f005d00de3c1800105d612bc01b404988060baa023c0010f06072a00ac45b0626043ca26816304ea005201bc6c90a2a11f4285402189a20082014c825000a01a4160401d904a0baa002c01d000a517a00ec00505820014014800107be007401e83790056209c5888b0f24aa4a446ad402b9f9e0002014c005101e26fc68e8d251a9e00a40008423104e2bcc0408b1080531fec002c005173a00145c7801d000200a401e8fcf231a2d245ad820924a900a60028b8f144e0e540008423160e2094011881115da26fc10c802a800b00145c68005003a00040148037007a4634a5f8209168e49545ac4037872a20444df8d1d1a4a353c0008423160a4e7c01f4029800a00740008029007a4634a5f820905b202ea014c005072a203c4df8d1d000234946a78825099202ec21180811609001600280371022271460e882509a2008402c4005806e00740028001079e0f748c68bc7121e16e40738c55011a0bfc412851914bd001601b880f137e34740008d4f104a13242688021000a00a40248ad680530004211810a80432f1c00086cf061212bc28a8076803b00849db802128b60074007880f137a35cc01080470052203c4e28c1d104e2b64412805b088e556a02dc45b0d9e20246e582a308e2131c0d184a509f20052023c0010846204483189bf163227fc5798e7500573474692803e804300ac010801d001e203c4e289bd183a35cc25f8b83159e011c41280751ece2da2023d3ed2a4500ae00e8811004212fc5ac8b8d160a26fc6928aeb03da2b3a013c771071d008601088250275009600083cf1f060092010c02b001e007425f880d137e34940138663004202849c58443169d008640689bf195201840108acb1bf62c02010c01d101a26fc69289c71a26229468e83950002108c02d80610056003c00e84bf101a26fc69280270cba0a7c6548021008d0186015800f003a12fc40689bf1a4a009c32e829f15be00840d08a1516ad00ae00e84bf101a26fc6928825027600ac5c78aed16b62c1c0f68ad0805712fc00e880d138e344c45289bd1ae626fc6928d1d072a0004211802b00c2018c02d8aca80c739e45708afb03da2d92030c01d097e20344df8d25053e20944e38d13114a271460e8ca91a3a00041ca84230056008402c804700b72aec0da8ab880b32e2c3cf94d2808f011c0f68049a17e285458140479bf62b5a010c45b00020f3c00786cf024200847c18047064e1f24071822502d201640a94047a43a0bec7a9827a805720344e38d13114a26fc6928d1d0002108c5aa8af929c200fa013cb7f16a62b2457f81ed15c900960008339178a10240c283c8803b007402393b6803b011ca2d8047001e20344de8d730052003c0128047004e12fc406801d138a30747ab89bf19523474024802b148e199c3349491104e34dc58c8abd16361e7c9af870300b637ac1824027808e516c0078047101a26f40138047001e12fc4068a47138e260c4e28c1d137e32a40128049104a52444138b19157a285c015955b0f3e3aac086402b805601843e48224808f00040248377097e00dc023404980924edc0248b9d00922c1425f8049000202ec07f80010846042c5c6406188b606e43678545014607ec7eb805988e20f1a024c037097e20444df8ca902ad00de4128022804b12fc0008025006e0ddc9db804780020f7c19c8d65062e36b201bc025276e000425f8025101a26fc5828ca903be02ea019c80d137e2c1465481de800f001c5c6402b80020ddc1ef86cf010e0d3c2688dcb289e02fa014c827291e4f82013c2931ae60d02012c4bf104a008c4138b1916223cfc587402380020f3c26884af178e01dc15683290442146a010c45b0d9e119c40484c70029007632e8a46802f049c000400f800228b40144009987e356c5a340079bf22d1a002cb570342209c50a8b1101762b7a001ca2d0003001400e84b7003a0a2400280410002091c15b82c3001e010c013802b000601641db83ed1cfa001c83e88fb123225f4718843b00e610bc07b826f04d60c6c44d808b0cb244b2001c02b004a1b243c18005001e010c0208001003a091c15b802700920a2416183950a02000c73e80d701a2001c47d891912d225f44d7841f01ee0024030831b010a10bc1f583f5033222b44948159002e1b14421401780c2010407b86a7058609dc1d592331dca174413f849d002e07c490a84ad041e14341a4847b0c49005e36487c50e4e38141804009803a0adc00280410002091c07b841f001e010c02482c3004a1b6c03185cd006e019c0f881e7178214a413792e311360024083824f06e5001e0028001003a091c012800f008632a469285b5002e0d22001c02b004e0074144802311f624644be89af003a0adc00280410002091c07b841f001e010c1e080490586009436d80210006001c03185cd006e011c0f8858103b21ad4213836e8043007415b80050082000412380f7083e009400780430f060f041da80490d4e0b0c36d80091812259447b86d9041200cc00685290b02141c35a818908561f543f580210155002600e82b7000a))) (q (q (ReplayFast.packedGroup 6 0x37ec0228026805f00140218025002a00346378853005e07e2018c005000200a45ce8001000a00a4021800d1bae14ac36d804108462e0c5ac8e7701b2035c0688811137e26f44e38ca9179a35cc4c180310cae009a018c0290641009e07b85b51a6600c401e4025800a00040068dd70a56010c012802716d62d6c0d68c0f15a22e74000852b10a604442aa8425050a01aa013c005001a00046eb852b004a1b6c0218041102226fc4de89c7195234945e68d7313064654013803f008b19645b4403f8d56160469980f708462d646fd91090b6a302401ec6af00f20b140e99181116e22e444b892d0ce2041a013c0010a56010c6378f7b084900960008005005220441908001000a00346eb86c508220c8c32b80290a5601044e3898300022e0c35781c1089a112c1c183b5079e20a41c44015800a003400a8b9d102200140208001001a14ac6eb80cb002a2e0c4e38983137a35cc4df8ca90dfa1b6c5ac806d16d100563e28110801b00340018b9d00020014006822f007a0004002800d045e000c007400d802a2e7400a8b8d001a00540028043000200fc01280270b91005601f80011f9e009400a403f800a010c00680010082108c37e80cb033a195c40989bf137a271c6548d73130600fc022877117062da42e48e7907c22d648848b9d025e01b43ba8a8a808b0e3c5c6403f8002067487780410f8a1b3c3e1811f29960042006c00d173a00560028001008200a40018457050100360068015007b001401280030086010440989bf138a26f468e8ca9183a35cc01e8b5922122e345b48b951fda31842d0950926be2f2201ec00300023e4c20782c0804b0014012880f137e271460e89bd179a271c4c18d1d1a6e00f4692804300822d6473b8e7b10522e340008423079600fa01ec00100860104211802908ae04e405c8ca91a3a3fb41c680f7213237ec8848079007a363421c8066807b0b1427e935f077a2c6a014cdab19ae1b146ec4025861a001200ac00d000a0004020822f0196067432b9195002a009439a9195102226f46b98b5916d23f6c026828c804b09640d440158002067406590ef045e1f1402b86cf08ae1f0c39a80110ad6095c4f6400d800a00047e7800d001f06dc160400d800a00047e7822f0196067432b8b83001a0e0c00787350c1a0502007c0011a66407a006c0050002032c7e78811137a067432b9418800b003c002804b004a000402383df001a00545d0803700a60bac0fc906b046612246e58dbe802b00340028049101a26fc6548025008e005401482c100020de41ef82eb20d608cc236813306d1005601286c7001a00140258af10092003c5d2880d137a35cc4df8ca916be011c5c48a2f15aa013c00a8b6f08320a9473c80fd1bd61984807849d007a2d3439389e30a0a024c04a856325cd00f640689c51b2e33b42c18045292e0174236859117ee09ca006c00500962bc4024800f174a20344de8bcd16be009436d8047000239dc73d846d00a22e6c1248ba11a5a1b2400686f3041207e4667803d02362b52028c00107be2e245af8af11cee032419d880d138e260c07b89bd1ae62f344e28d971eae26fc65486db145e108c37e806d16de017c0b18b4d0b06176c75b86b50cae197c0bd8051022e048a028cb4d15aa09d402290f10bcd012e002804916be0094000804707be3a5c9c04025800a2e945c98047001e0144578880f138a33b40248b5f004a01545cd804b04921dc450a8ba10f3a1f7c257834f04da372c10486dd038d01560028ba1000a00040238059007a2b54012804916be2e4c0288af1101e26f46b98bcd137e32a468e8ba5145e016c5b78e7901fa306c7f68deb201e460402a82e880b300140248212804b003c002804916be2e4c0288af1101e271c4c189c5183a33b44df8ca91a3a26f45d28047171228bc0008c191cee3fb45a68e7b01ee00f423b8ad51bd603340128b9b00964d7c18f87750cbe1382012cba11ae62b547898b6f019205c40008025012e02342059295080d0146002804700a2132440689bf19522d7c000837707be0bac26884af045a0fcc1b080c91b9616ec8f4803d05790146023800106ee00140248b5f1cee03246d6833902e1012600280d2808f00145d08059000a003c00087830d92011c9ef880f006e26fc654802b16be16d4236800d0112290c29c8a5f0a0e02347924047808e045c02c86c90f060014585800f17120004211802b16be20444e3898300a201243c18037001e00140158b89174a2d347c8872905d6134475b958d0cae4f9c6e68bb308ba0f1ca2b92a080a320444e38983137a2f344e28c1d137e32a45d28a2f221239dc2da80d101ee01e423685110de62e6c3a08b4d0b0611bc7a586b500a209341624059800a2e840028b93161603bc4df8d251a3a28bc000842300b22bc483181b480b3003c0028b93008e01845af8059022e2e9458580ef138e260c4de8d73179a271460e89bf1a4a32a468e8b89145e0004211838300462c8c1df8c19169a01340348b6f0832182c7f68b9b0e6a0d6403780730ee21dd4274830909fa018c0088d790192076c1358fa501ea4602039c9bd179a27147ab86050bb21f9a037c265061e3cbc93582bf07e101a60268b23077e0e0c5d28b93171228bc30180351736012c96a935f0ee6079c03180c91ada051c0e080f506e21abc18186b480c7) (ReplayFast.packedGroup 5 0xec02080030017115c1f24009800a002a003c001001e0cbc0168009000e1e3439d885321ca004c00e8109002a005a00ec78d0a3d0056007802d0012001c009873b0f1a0e8442a800121ca0cbc4ed822900721b1c3df83191bb604a4013401380021cec429878d04521c44015400980020f7c43e8cc8800f00040078de1001e00b4004800717410026007802d0002027400a8213000f003c003882500020f8c0e54007801e00b400380151742003c01680090026001c00a80170f2a007200bc001065e1d1c6a58cb90136166c21e830b29510056000832f0e8e352c09f4007801e00b400380150075001e00b88250c9a2d6440989bf1a3a00040e58771000d005e000800f0efa20940e540138002003c00b8de10025005e00081e5070616c2009c00f000216540168013002a005a016c0f1000100ae000832f0e86166c872830b0b2632e4361401596162d7c15e947515a90026000800f1bc20024007872f00020cbc00a8035037213046a588551972009c3df87ff0c6a1632013cdb320de03aa00ac00f06562d6400480150002003c397802707c61482013c32b0065009600081cb0f2a0baa004c649001e0cac5ac800f06562e3400a800f004a00042ca832b0011009600083e30706099a00ac00f06561932007c0050c9a0014000801507be0e7c0074015802a00045168021800a193200bc0030c99005600280010296001432680118022001401d8353104a00da008c005046a004417781a7043200ec16d828905860004211802b048e00540f882491a86265c4ce899f1a3a34944c189032a1207b41a68c1506e6036441b8a8a802b001401d8353104a0082008c005001f00ec005c8250046070a002c001000a0104006800f1bae2d0400581d4801f00440008005001a0954020800f0a0e063c00b8015004a2e0c5678811137a35cc33c4025805a003200ac00d0022000400282550082003c283818f002e064c1ef80710666316c014813100be009440480151b96116424482750a7e17b434c8ddc804b20143759428802b00040028029019600440068255008220246e583550dee07e425c846b088215a426c400f80220004002800d1f9e003c0008c5b1cb60b8416e85bf07be43bc0ce944d20de1bbc40293db06cd00460008005001a095462d804106ee0054008850700ee0b8c1c24011800200140068c5b06ee019420884130022103c1ef83e7032620149c0957f1cbe27b42aa883e802b000462d811d093500360068015004a009c5768b97142a2e743ce8110804f00140218001001a375c0188811138e260c4de8d73179a26fc6928ca90a561b6c0208423232a00bc5ac91091812)) (q (ReplayFast.packedGroup 3 0xe0008003084620945c98a2f16162bc45af880f043226fc73d80191a3a349423f8395014a1b82004c001000631bc6af8cb8800f369400040038002000c6eb80010012000c3c6873b21ca0cbc00e8d4b01c1000e0048001000e003c00180231741001e0078009000e004c5b7801f16d1004e004800f0026005400080170047103416040178012003c0098ba1002b00040038de109ee007c195877d16be2c2c5c98b891736152c5f48c0702122d32009c00f008217a45d08041000200246f08b5f016a2c2c5c48a2f00760cac01185f71646204c08089bd04a20ffc915400f904a0094004c0050c9a001400380010012) (q (ReplayFast.packedGroup 2 0x840008003145a0094412800300022e8420681d48007001c001813b0006001400083df073e098a003c64d000b000c002800109ee006a001c0030002002402080070052002a004c0030002001c04e8010800f1934001c00d000600243c680070581000e00680011bc20034012800d0002000c206801f0581) (ReplayFast.packedGroup 0 0x8003145a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173072 : (runProg 6 (evenMask 217) (s2173072,get4 s2173072 0) p2173072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2173072 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2911 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3912,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1546 27),Z2257⟩,⟨⟨(R u7 Z296 7),Z3385,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,Z3983,Z988,Z988⟩,Z1715,Z2412⟩,⟨⟨Z487,Z3578,Z487,Z487⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z656 u46 46),Z3761,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1417,Z4141,Z1417,Z1417⟩,Z2025,Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3103 u123 123) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3928,Z872,Z872⟩,(R Z1586 u91 91),Z2275⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3433,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4001,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1749,Z2432⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3619,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1186,Z4087,Z1186,Z1186⟩,Z1895,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3810,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1459,(R Z4161 u53 53),Z1459,Z1459⟩,(R u121 Z2096 121),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),Z3947,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1621,(R u110 Z2362 110)⟩,⟨⟨(R u65 Z409 65),Z3479,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z4020,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,(R u110 Z2474 110)⟩,⟨⟨Z569,Z3654,Z569,Z569⟩,⟨(R u121 Z1261 121),Z4105,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1947 70),Z2689⟩,⟨⟨Z739,Z3860,Z739,Z739⟩,Z1492,(R u110 Z2150 110),Z2840⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z949 u91 91),Z3965,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨Z451,Z3521,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1823 u44 44) u52 52),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z612,Z3712,Z612,Z612⟩,⟨(R Z1317 u122 122),Z4123,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1993 71),Z2739⟩,⟨⟨Z777,Z3884,Z777,Z777⟩,(R u126 Z1522 126),Z2203,Z2869⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3916,Z845,Z845⟩,Z1558,Z2262⟩,⟨⟨(R u71 Z303 71),Z3403,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z3989,Z992,Z992⟩,Z1722,Z2416⟩,⟨⟨Z501,Z3593,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,Z2621⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3775,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1421,Z4146,Z1421,Z1421⟩,Z2038,(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u61 (R u57 Z3124 57) 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3932,Z878,Z878⟩,Z1595,(R u110 Z2304 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3439,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,(R Z4005 u53 53),Z1035,Z1035⟩,Z1757,Z2444⟩,⟨⟨Z554,Z3629,Z554,Z554⟩,⟨Z1200,Z4092,Z1200,Z1200⟩,Z1905,Z2677⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1471,(R u121 Z2104 121),Z2823⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨(R u27 Z907 27),Z3953,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1636 u128 128),(R u126 (R u110 Z2367 110) 126)⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨(R u6 Z1073 6),Z4024,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,(R u121 Z2519 121)⟩,⟨⟨Z578,Z3661,Z578,Z578⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z4109,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,Z1958,Z2693⟩,⟨⟨Z749,Z3864,Z749,Z749⟩,Z1508,(R u110 Z2161 110),Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,(R Z3969 u53 53),Z954,Z954⟩,(R u65 Z1685 65),Z2392⟩,⟨⟨Z463,Z3548,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4042,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1828,Z2570⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,⟨(R Z1321 u122 122),(R Z4127 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨Z787,Z3897,Z787,Z787⟩,Z1528,Z2218,(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z3920,Z852,Z852⟩,Z1569,Z2266⟩,⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z3993,Z999,Z999⟩,Z1733,Z2421⟩,⟨⟨(R Z521 u91 91),Z3603,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1168,Z4079,Z1168,Z1168⟩,Z1879,Z2630⟩,⟨⟨(R u70 Z676 70),Z3782,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1425 u91 91),Z4150,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2049,Z2792⟩⟩,⟨⟨⟨Z88,Z3211,Z88,Z88⟩,⟨Z886,Z3938,Z886,Z886⟩,(R (R Z1610 u28 28) u64 64),(R u110 Z2311 110)⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4009,Z1043,Z1043⟩,Z1768,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨Z1210,Z4096,Z1210,Z1210⟩,(R u6 Z1924 6),Z2681⟩,⟨⟨(R u71 Z721 71),Z3828,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2112,(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z189,Z3321,Z189,Z189⟩,⟨(R u27 Z916 27),Z3957,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1640,(R u126 (R u110 Z2372 110) 126)⟩,⟨⟨Z431,Z3505,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4028,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1798,(R u121 Z2528 121)⟩,⟨⟨Z586,Z3672,Z586,Z586⟩,⟨(R (R Z1295 u28 28) u58 58),Z4114,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u7 Z1968 7),Z2697⟩,⟨⟨Z758,Z3868,Z758,Z758⟩,Z1512,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z3973,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1696,Z2399⟩,⟨⟨Z472,Z3566,Z472,Z472⟩,⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1833,Z2583⟩,⟨⟨(R Z630 u69 69),Z3724,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z4132,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59)⟩,Z2005,Z2753⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1537,(R Z2222 u123 123),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3924,Z860,Z860⟩,(R Z1581 u91 91),Z2270⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨Z1003,Z3997,Z1003,Z1003⟩,Z1744,Z2427⟩,⟨⟨Z528,Z3615,Z528,Z528⟩,⟨Z1176,Z4083,Z1176,Z1176⟩,Z1886,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3787,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u61 Z1437 61),Z4155,(R u61 Z1437 61),(R u61 Z1437 61)⟩,Z2060,(R u126 Z2797 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3943,Z895,Z895⟩,Z1615,(R u110 Z2356 110)⟩,⟨⟨(R u65 Z402 65),Z3470,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z4015,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,(R u110 Z2463 110)⟩,⟨⟨Z564,Z3647,Z564,Z564⟩,⟨(R u121 Z1249 121),Z4101,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u110 (R u70 Z1940 70) 110),Z2685⟩,⟨⟨(R u71 Z729 71),Z3832,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2836⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3961,Z931,Z931⟩,(R u65 Z1670 65),Z2383⟩,⟨⟨Z440,Z3512,Z440,Z440⟩,⟨(R u70 Z1095 70),Z4034,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1806,Z2537⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1300,(R Z4118 u53 53),Z1300,Z1300⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨Z768,Z3875,Z768,Z768⟩,(R u126 Z1517 126),(R (R Z2195 u44 44) u59 59),Z2858⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z3979,Z982,Z982⟩,Z1704,Z2408⟩,⟨⟨(R u27 Z480 27),Z3572,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1839,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3757,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1413,Z4136,Z1413,Z1413⟩,Z2017,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1541 27),Z2253,(R Z2907 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2942 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3913,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),Z2258⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z3984,Z989,Z989⟩,Z1716,Z2413⟩,⟨⟨(R u27 Z490 27),Z3579,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3762,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1418,(R Z4142 u53 53),Z1418,Z1418⟩,Z2028,(R u126 Z2784 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3104 u122 122) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,(R Z3929 u53 53),Z873,Z873⟩,Z1587,Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3434,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z4002,Z1031,Z1031⟩,Z1751,Z2433⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3620,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1194,Z4089,Z1194,Z1194⟩,(R Z1900 u69 69),Z2674⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1465,Z4162,Z1465,Z1465⟩,(R u121 Z2098 121),Z2813⟩⟩,⟨⟨⟨Z141,(R (R (R Z3260 u123 123) u125 125) u128 128),Z141,Z141⟩,⟨Z902,Z3948,Z902,Z902⟩,Z1624,(R u126 (R u110 Z2363 110) 126)⟩,⟨⟨(R u65 Z411 65),Z3486,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z4021,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R u110 Z2476 110)⟩,⟨⟨Z574,Z3656,Z574,Z574⟩,⟨(R Z1263 u91 91),Z4106,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u110 (R u70 Z1949 70) 110),Z2690⟩,⟨⟨Z743,Z3861,Z743,Z743⟩,Z1493,Z2152,Z2841⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u91 91),Z3966,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1681 65),Z2388⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z616,Z3713,Z616,Z616⟩,⟨(R Z1318 u122 122),Z4124,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1994 71),Z2742⟩,⟨⟨Z781,Z3885,Z781,Z781⟩,(R u126 Z1523 126),Z2211,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3917,Z847,Z847⟩,Z1562,Z2263⟩,⟨⟨(R u71 Z308 71),Z3410,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z3990,Z993,Z993⟩,Z1724,Z2418⟩,⟨⟨Z504,Z3598,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),Z2623⟩,⟨⟨(R u70 Z670 70),Z3776,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1422 u91 91),Z4147,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2042,(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u61 (R Z3129 u53 53) 61) u62 62),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3933,Z880,Z880⟩,Z1601,(R u110 Z2306 110)⟩,⟨⟨Z368,Z3441,Z368,Z368⟩,⟨Z1037,(R Z4006 u53 53),Z1037,Z1037⟩,Z1758,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z556,Z3632,Z556,Z556⟩,⟨Z1202,Z4093,Z1202,Z1202⟩,(R u6 Z1912 6),Z2678⟩,⟨⟨(R u71 Z714 71),Z3825,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R u121 Z2106 121),Z2824⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨(R u27 Z909 27),Z3954,(R u27 Z909 27),(R u27 Z909 27)⟩,(R Z1637 u128 128),(R u110 Z2368 110)⟩,⟨⟨Z424,Z3495,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1794,(R u121 Z2522 121)⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z4110,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,(R u7 Z1962 7),Z2694⟩,⟨⟨Z751,Z3865,Z751,Z751⟩,Z1509,(R Z2167 u122 122),Z2846⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,(R Z3970 u53 53),Z957,Z957⟩,Z1687,Z2393⟩,⟨⟨Z466,Z3550,Z466,Z466⟩,⟨(R u7 Z1116 7),(R Z4043 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1829,Z2574⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,⟨(R u27 Z1339 27),Z4128,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨Z789,Z3898,Z789,Z789⟩,Z1534,(R Z2219 u123 123),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3921,Z854,Z854⟩,Z1570,Z2267⟩,⟨⟨(R u71 Z312 71),Z3417,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z3994,Z1000,Z1000⟩,Z1736,Z2422⟩,⟨⟨(R Z525 u91 91),Z3610,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1170,Z4080,Z1170,Z1170⟩,Z1881,Z2632⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3783,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R Z1426 u91 91),Z4152,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2051,(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 Z3225 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3940,Z889,Z889⟩,(R (R Z1612 u28 28) u64 64),Z2315⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3449,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1045,Z4010,Z1045,Z1045⟩,Z1769,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z561,Z3642,Z561,Z561⟩,⟨Z1212,(R Z4097 u53 53),Z1212,Z1212⟩,(R Z1926 u46 46),Z2682⟩,⟨⟨(R u71 Z723 71),Z3829,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2117,Z2833⟩⟩,⟨⟨⟨Z190,Z3322,Z190,Z190⟩,⟨Z921,Z3958,Z921,Z921⟩,(R u1 Z1644 1),(R u126 (R u110 Z2374 110) 126)⟩,⟨⟨Z433,Z3508,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4029,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,(R u121 Z2529 121)⟩,⟨⟨Z587,Z3689,Z587,Z587⟩,⟨Z1296,Z4115,Z1296,Z1296⟩,(R u7 Z1971 7),Z2698⟩,⟨⟨Z760,Z3870,Z760,Z760⟩,Z1513,(R (R Z2192 u41 41) u44 44),Z2855⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3974,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1698,Z2401⟩,⟨⟨Z473,Z3568,Z473,Z473⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1834,(R Z2588 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3733,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z4133,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59)⟩,Z2011,Z2765⟩,⟨⟨(R u1 Z798 1),Z3903,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1538,Z2250,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3925,Z863,Z863⟩,(R Z1582 u91 91),Z2271⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z3998,Z1004,Z1004⟩,Z1745,Z2429⟩,⟨⟨Z529,Z3616,Z529,Z529⟩,⟨Z1178,Z4084,Z1178,Z1178⟩,Z1889,Z2643⟩,⟨⟨(R u7 Z691 7),Z3789,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1449 u25 25),Z4157,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2061,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3944,Z896,Z896⟩,Z1616,(R u126 (R u110 Z2358 110) 126)⟩,⟨⟨(R u65 Z403 65),Z3471,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z4016,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1775,(R u110 Z2465 110)⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,⟨(R u121 Z1251 121),Z4102,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),Z2686⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2837⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3328,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3962,Z937,Z937⟩,(R u65 Z1673 65),Z2384⟩,⟨⟨Z442,Z3514,Z442,Z442⟩,⟨(R u70 Z1097 70),Z4035,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1812,Z2541⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1303,Z4119,Z1303,Z1303⟩,(R u7 Z1978 7),Z2730⟩,⟨⟨Z771,Z3880,Z771,Z771⟩,Z1518,Z2197,Z2859⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z3980,Z984,Z984⟩,Z1705,Z2409⟩,⟨⟨Z481,Z3574,Z481,Z481⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1841,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1414,Z4137,Z1414,Z1414⟩,Z2019,Z2780⟩,⟨⟨(R u65 Z826 65),Z3907,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1543,Z2254,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2943 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3914,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1552 27),Z2259⟩,⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3987,Z990,Z990⟩,Z1720,Z2414⟩,⟨⟨(R u27 Z493 27),Z3589,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1152 71),(R Z4058 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3763,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1419,Z4143,Z1419,Z1419⟩,Z2033,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 (R u57 Z3117 57) 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,(R Z3930 u53 53),Z875,Z875⟩,Z1589,(R (R Z2298 u41 41) u46 46)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3436,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,Z1752,Z2434⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3623,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1196,Z4090,Z1196,Z1196⟩,(R Z1901 u69 69),Z2675⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1466,Z4164,Z1466,Z1466⟩,(R u121 Z2100 121),Z2814⟩⟩,⟨⟨⟨Z161,(R (R Z3261 u125 125) u128 128),Z161,Z161⟩,⟨(R u27 Z903 27),Z3951,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1634,(R u126 (R u110 Z2365 110) 126)⟩,⟨⟨(R u65 Z412 65),Z3488,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,(R Z2486 u128 128)⟩,⟨⟨Z575,Z3658,Z575,Z575⟩,⟨Z1269,Z4107,Z1269,Z1269⟩,(R u70 Z1950 70),Z2691⟩,⟨⟨Z745,Z3862,Z745,Z745⟩,(R Z1505 u62 62),(R u110 Z2154 110),Z2843⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3967,Z951,Z951⟩,(R u65 Z1682 65),Z2389⟩,⟨⟨Z457,Z3545,Z457,Z457⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z618,Z3715,Z618,Z618⟩,⟨(R Z1319 u122 122),Z4125,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1997 71),Z2745⟩,⟨⟨Z784,Z3886,Z784,Z784⟩,(R u126 Z1525 126),Z2214,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3918,Z849,Z849⟩,Z1563,Z2264⟩,⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z3991,Z995,Z995⟩,Z1727,Z2419⟩,⟨⟨Z507,Z3599,Z507,Z507⟩,⟨Z1158,Z4077,Z1158,Z1158⟩,(R (R Z1875 u5 5) u53 53),Z2626⟩,⟨⟨(R u70 Z673 70),Z3778,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1423 u91 91),(R Z4148 u53 53),(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2043,(R u126 Z2790 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u126 (R u110 Z3204 110) 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3934,Z882,Z882⟩,(R Z1608 u28 28),(R u110 Z2307 110)⟩,⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4007,Z1039,Z1039⟩,Z1760,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z557,Z3633,Z557,Z557⟩,⟨Z1204,Z4094,Z1204,Z1204⟩,(R u6 Z1918 6),Z2679⟩,⟨⟨(R u71 Z717 71),Z3826,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R u121 Z2107 121),(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨Z911,Z3955,Z911,Z911⟩,(R Z1638 u128 128),(R u126 (R u110 Z2369 110) 126)⟩,⟨⟨Z425,Z3500,Z425,Z425⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1795,(R u121 Z2523 121)⟩,⟨⟨Z580,Z3668,Z580,Z580⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z4112,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,(R u7 Z1965 7),Z2695⟩,⟨⟨Z752,Z3866,Z752,Z752⟩,Z1510,Z2170,Z2847⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3971,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1693,Z2394⟩,⟨⟨Z468,Z3563,Z468,Z468⟩,⟨(R u7 Z1118 7),Z4044,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1830,Z2579⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u27 (R Z1343 u25 25) 27) u28 28),Z4129,(R (R u27 (R Z1343 u25 25) 27) u28 28),(R (R u27 (R Z1343 u25 25) 27) u28 28)⟩,(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨Z791,Z3900,Z791,Z791⟩,(R u27 Z1535 27),(R Z2220 u123 123),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3922,Z856,Z856⟩,Z1575,Z2268⟩,⟨⟨(R u71 Z313 71),Z3420,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z3995,Z1001,Z1001⟩,Z1741,Z2424⟩,⟨⟨(R Z526 u91 91),Z3613,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1172,Z4081,Z1172,Z1172⟩,Z1883,Z2639⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3784,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1428,(R Z4153 u53 53),Z1428,Z1428⟩,Z2054,(R u126 Z2794 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 Z3226 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3941,Z892,Z892⟩,(R (R Z1613 u28 28) u64 64),Z2317⟩,⟨⟨(R u65 Z396 65),Z3452,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4013,Z1048,Z1048⟩,Z1772,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z562,Z3644,Z562,Z562⟩,⟨Z1213,Z4098,Z1213,Z1213⟩,(R u70 Z1935 70),Z2683⟩,⟨⟨(R u71 Z726 71),Z3830,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2834⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3959,Z925,Z925⟩,(R u1 Z1647 1),(R u110 Z2377 110)⟩,⟨⟨Z434,Z3509,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,(R u121 Z2531 121)⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,⟨Z1297,Z4116,Z1297,Z1297⟩,(R u7 Z1973 7),Z2699⟩,⟨⟨Z761,Z3871,Z761,Z761⟩,(R u126 Z1514 126),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2856⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3977,Z978,Z978⟩,Z1699,Z2404⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4050,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1835,(R Z2589 u122 122)⟩,⟨⟨Z633,Z3735,Z633,Z633⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4134,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,Z2013,Z2766⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3904,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u27 Z1539 27),Z2251,Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3926,Z866,Z866⟩,(R Z1583 u91 91),Z2272⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1005,Z3999,Z1005,Z1005⟩,Z1746,Z2430⟩,⟨⟨Z532,Z3617,Z532,Z532⟩,⟨Z1181,(R Z4085 u53 53),Z1181,Z1181⟩,Z1890,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3791,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1455,(R Z4158 u53 53),Z1455,Z1455⟩,Z2063,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3257,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3945,Z897,Z897⟩,Z1618,(R u110 Z2360 110)⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4018,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,Z2468⟩,⟨⟨Z566,Z3652,Z566,Z566⟩,⟨(R u121 Z1252 121),Z4103,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),Z2687⟩,⟨⟨(R u71 Z732 71),Z3858,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R u110 Z2144 110),Z2838⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3331,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u91 91),Z3963,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1675 65),Z2385⟩,⟨⟨Z443,Z3515,Z443,Z443⟩,⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1820 u44 44) u52 52),Z2560⟩,⟨⟨(R Z604 u5 5),Z3708,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1307,Z4120,Z1307,Z1307⟩,(R u71 Z1988 71),Z2733⟩,⟨⟨Z772,Z3881,Z772,Z772⟩,Z1519,Z2198,Z2862⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z3981,Z985,Z985⟩,Z1707,Z2410⟩,⟨⟨(R u27 Z484 27),Z3575,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,Z2594⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1415,Z4139,Z1415,Z1415⟩,Z2022,(R u126 Z2781 126)⟩,⟨⟨(R u65 Z828 65),Z3908,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,Z2255,(R Z2909 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2944 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3915,Z840,Z840⟩,(R u27 Z1553 27),Z2261⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z991,Z3988,Z991,Z991⟩,Z1721,Z2415⟩,⟨⟨Z496,Z3591,Z496,Z496⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3764,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1420,Z4144,Z1420,Z1420⟩,Z2034,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 (R u57 Z3118 57) 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3931,Z876,Z876⟩,Z1590,(R u110 Z2303 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3437,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4004,Z1034,Z1034⟩,Z1754,Z2435⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3625,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1198,Z4091,Z1198,Z1198⟩,(R Z1902 u69 69),Z2676⟩,⟨⟨(R u7 Z704 7),Z3820,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1468,Z4166,Z1468,Z1468⟩,(R u121 Z2102 121),Z2815⟩⟩,⟨⟨⟨Z162,(R (R Z3263 u123 123) u125 125),Z162,Z162⟩,⟨Z905,Z3952,Z905,Z905⟩,(R Z1635 u128 128),(R u110 Z2366 110)⟩,⟨⟨Z417,Z3489,Z417,Z417⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1786,(R u121 Z2516 121)⟩,⟨⟨Z577,Z3660,Z577,Z577⟩,⟨Z1286,(R Z4108 u53 53),Z1286,Z1286⟩,(R u110 (R u70 Z1951 70) 110),Z2692⟩,⟨⟨Z746,Z3863,Z746,Z746⟩,(R Z1506 u62 62),(R u110 Z2156 110),Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3968,Z952,Z952⟩,(R u65 Z1684 65),Z2390⟩,⟨⟨Z459,Z3546,Z459,Z459⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,Z1827,Z2568⟩,⟨⟨Z619,Z3716,Z619,Z619⟩,⟨(R Z1320 u122 122),Z4126,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨Z786,Z3896,Z786,Z786⟩,(R u126 Z1526 126),(R Z2217 u123 123),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z3919,Z850,Z850⟩,Z1564,Z2265⟩,⟨⟨(R u71 Z310 71),Z3413,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z3992,Z998,Z998⟩,Z1731,Z2420⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,⟨Z1163,Z4078,Z1163,Z1163⟩,(R (R Z1876 u5 5) u53 53),Z2627⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3780,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R Z1424 u91 91),Z4149,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2045,Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3937,Z884,Z884⟩,(R (R Z1609 u28 28) u64 64),(R u110 Z2309 110)⟩,⟨⟨(R u1 Z373 1),Z3445,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4008,Z1041,Z1041⟩,Z1763,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z559,Z3635,Z559,Z559⟩,⟨Z1207,Z4095,Z1207,Z1207⟩,(R u6 Z1921 6),Z2680⟩,⟨⟨(R u71 Z720 71),Z3827,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R u121 Z2109 121),(R Z2830 u53 53)⟩⟩,⟨⟨⟨Z188,Z3320,Z188,Z188⟩,⟨(R u27 Z913 27),Z3956,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1639 u128 128),(R u126 (R u110 Z2371 110) 126)⟩,⟨⟨Z428,Z3501,Z428,Z428⟩,⟨(R u6 Z1077 6),(R Z4027 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1797,(R u121 Z2525 121)⟩,⟨⟨Z583,Z3670,Z583,Z583⟩,⟨(R (R Z1294 u25 25) u58 58),Z4113,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u7 Z1967 7),Z2696⟩,⟨⟨Z755,Z3867,Z755,Z755⟩,(R u126 Z1511 126),Z2188,Z2849⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3355,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3972,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1695,Z2395⟩,⟨⟨Z469,Z3564,Z469,Z469⟩,⟨(R u7 Z1120 7),Z4045,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1831,Z2580⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z4131,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59)⟩,(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,Z1536,(R Z2221 u123 123),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3923,Z858,Z858⟩,Z1576,Z2269⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z3996,Z1002,Z1002⟩,Z1742,Z2425⟩,⟨⟨Z527,Z3614,Z527,Z527⟩,⟨Z1174,Z4082,Z1174,Z1174⟩,Z1884,(R Z2641 u123 123)⟩,⟨⟨Z686,Z3786,Z686,Z686⟩,⟨(R u61 Z1432 61),Z4154,(R u61 Z1432 61),(R u61 Z1432 61)⟩,Z2059,(R u126 Z2796 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 Z3227 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3942,Z894,Z894⟩,Z1614,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4014,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1773,(R u110 Z2462 110)⟩,⟨⟨Z563,Z3645,Z563,Z563⟩,⟨Z1214,Z4099,Z1214,Z1214⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨(R u71 Z727 71),Z3831,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2835⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3325,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3960,Z928,Z928⟩,(R (R Z1661 u41 41) u49 49),Z2382⟩,⟨⟨Z437,Z3510,Z437,Z437⟩,⟨(R u70 Z1093 70),Z4032,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1803,(R u121 Z2532 121)⟩,⟨⟨Z599,Z3692,Z599,Z599⟩,⟨Z1298,Z4117,Z1298,Z1298⟩,(R u7 Z1976 7),Z2727⟩,⟨⟨Z763,Z3872,Z763,Z763⟩,(R u126 Z1516 126),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2857⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3978,Z979,Z979⟩,Z1701,Z2406⟩,⟨⟨(R u27 Z477 27),Z3570,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1836,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1412,(R Z4135 u53 53),Z1412,Z1412⟩,Z2016,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1540 27),Z2252,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3102 u122 122) u123 123),Z35,Z35⟩,⟨Z868,Z3927,Z868,Z868⟩,(R Z1585 u91 91),Z2274⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3432,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4000,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1748,Z2431⟩,⟨⟨Z538,Z3618,Z538,Z538⟩,⟨Z1184,Z4086,Z1184,Z1184⟩,Z1892,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3792,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1456,(R Z4159 u53 53),Z1456,Z1456⟩,(R u121 Z2093 121),Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3946,Z898,Z898⟩,Z1619,(R u126 (R u110 Z2361 110) 126)⟩,⟨⟨(R u65 Z408 65),Z3477,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4019,Z1057,Z1057⟩,Z1778,(R u110 Z2472 110)⟩,⟨⟨Z568,Z3653,Z568,Z568⟩,⟨(R u121 Z1260 121),Z4104,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u110 (R u70 Z1946 70) 110),Z2688⟩,⟨⟨Z735,Z3859,Z735,Z735⟩,Z1487,(R u110 Z2148 110),Z2839⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3333,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u91 91),Z3964,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1676 65),Z2386⟩,⟨⟨Z450,Z3517,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1821 u44 44),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,⟨Z1312,Z4122,Z1312,Z1312⟩,(R u71 Z1991 71),Z2738⟩,⟨⟨Z775,Z3883,Z775,Z775⟩,(R u126 Z1520 126),Z2201,Z2863⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3384,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z3982,Z986,Z986⟩,Z1710,Z2411⟩,⟨⟨(R u27 Z486 27),Z3577,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,Z2613⟩,⟨⟨(R u6 Z650 6),Z3760,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1416,Z4140,Z1416,Z1416⟩,Z2023,Z2782⟩,⟨⟨(R u65 Z830 65),Z3911,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1545 27),Z2256,(R Z2910 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173072 ok2173072)
